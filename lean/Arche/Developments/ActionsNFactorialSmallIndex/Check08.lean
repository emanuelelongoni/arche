import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Developments.ActionsNFactorialSmallIndex.Check08
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

lemma point {n : ℕ} (x : Fin n) :
    (stabilizer (Perm (Fin n)) x).index = n ∧
    (stabilizer (Perm (Fin n)) x).normalCore = ⊥ := by
  refine ⟨by rw [index_stabilizer_of_transitive, Nat.card_fin], bot_unique ?_⟩
  intro g hg
  apply Perm.ext
  intro y
  let a := swap x y
  have fix : (a⁻¹ * g * (a⁻¹)⁻¹) • x = x := hg a⁻¹
  have eq := congrArg (a • ·) fix
  simpa [mul_smul, a, Perm.smul_def] using eq

def Refutes (H : Subgroup G) :=
  ¬ H.Normal ∧ ¬ Nonempty ((G ⧸ H.normalCore) ≃* Perm (Fin H.index))

lemma small [Finite G] (H : Subgroup G) (hn : ¬ H.Normal)
    (lt : Nat.card G < H.index.factorial) : Refutes H := by
  refine ⟨hn, ?_⟩
  rintro ⟨e⟩
  have h := H.normalCore.index_dvd_card
  rw [index_eq_card, Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin] at h
  exact lt.not_ge (Nat.le_of_dvd Nat.card_pos h)

lemma three [Finite G] (H : Subgroup G) (hi : H.index = 3) : ¬ Refutes H := by
  classical
  rintro ⟨hn, no⟩
  have d := H.index_normalCore_dvd_factorial_index
  rw [hi] at d
  have b : H.normalCore.index ≤ 6 := Nat.le_of_dvd (by decide) d
  have p := H.normalCore.index_pos
  have t := relIndex_mul_index H.normalCore_le
  rw [hi] at t
  have ne : H.normalCore.relIndex H ≠ 1 := fun e =>
    hn ((le_antisymm H.normalCore_le (relIndex_eq_one.mp e)) ▸ H.normalCore_normal)
  have size : H.normalCore.index = 6 := by omega
  let f := toPermHom G (G ⧸ H)
  have top : f.range = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [← index_ker, ← H.normalCore_eq_ker, size, Nat.card_perm, ← index_eq_card, hi]
    rfl
  let _ := Fintype.ofFinite (G ⧸ H)
  let a := Fintype.equivFinOfCardEq (α := G ⧸ H)
    (show Fintype.card (G ⧸ H) = H.index by rw [← Nat.card_eq_fintype_card]; rfl)
  let e : Perm (G ⧸ H) ≃* Perm (Fin H.index) :=
    { a.permCongr with map_mul' := by intros; ext; simp }
  exact no ⟨(QuotientGroup.quotientMulEquivOfEq H.normalCore_eq_ker).trans
    ((QuotientGroup.quotientKerEquivOfSurjective f (MonoidHom.range_eq_top.mp top)).trans e)⟩

open DihedralGroup
abbrev D := DihedralGroup 4
def pair (i : ZMod 4) : Finset D := {1, sr i}
def reflection (i : ZMod 4) : Subgroup D :=
  Subgroup.ofDiv (pair i) ⟨1, (by decide : ∀ j, 1 ∈ pair j) i⟩
    ((by decide : ∀ j, ∀ a ∈ pair j, ∀ b ∈ pair j, a / b ∈ pair j) i)

abbrev S := Perm (Fin 4)
abbrev A := alternatingGroup (Fin 4)
def c : A := ⟨swap 0 1 * swap 1 2, by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
  decide⟩
def v : A := ⟨swap 0 1 * swap 2 3, by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap (by decide), Perm.sign_swap (by decide)]
  decide⟩
def cycles : Finset A := {1,c,c⁻¹}
def T : Subgroup A := Subgroup.ofDiv cycles ⟨1, by decide⟩ (by decide)
abbrev P := stabilizer S (3 : Fin 4)
def rot : S := swap 0 1 * swap 1 2 * swap 2 3
def square : Subgroup S := closure {rot, swap 0 2}

def s : S := swap 0 2
def L : Finset S := {1,rot,rot^2,rot^3,s,rot*s,rot^2*s,rot^3*s}
set_option maxHeartbeats 1500000 in
lemma squareSize : Nat.card square = 8 := by
  let U : Subgroup S := Subgroup.ofDiv L ⟨1, by decide⟩ (by decide)
  have eq : square = U := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro x (rfl | hx)
      · show rot ∈ L
        decide
      · change x = s at hx
        rw [hx]
        show s ∈ L
        decide
    · have a : rot ∈ square := subset_closure (by simp)
      have b : s ∈ square := subset_closure (by simp [s])
      intro x hx
      change x ∈ L at hx
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [square.one_mem, a, square.pow_mem a _, square.pow_mem a _, b,
        square.mul_mem a b, square.mul_mem (square.pow_mem a _) b,
        square.mul_mem (square.pow_mem a _) b]
  rw [eq]
  exact (Nat.card_eq_finsetCard L).trans (by decide)

theorem certificate :
    ¬ Refutes square ∧ (∀ i, Refutes (reflection i)) ∧
    ¬ Refutes (⊥ : Subgroup (Multiplicative (ZMod 4))) ∧ ¬ Refutes P ∧ Refutes T := by
  refine ⟨three square ?_, ?_, fun h => h.1 inferInstance, ?_, ?_⟩
  · rw [index_eq_card_div, squareSize, Nat.card_perm, Nat.card_fin]
    decide
  · intro i
    apply small
    · intro hn
      have m : sr i ∈ reflection i := (by decide : ∀ j, sr j ∈ pair j) i
      exact (by decide : ∀ j, r 1 * sr j * (r 1 : D)⁻¹ ∉ pair j) i (hn.conj_mem _ m (r 1))
    · have card : Nat.card (reflection i) = 2 :=
        (Nat.card_eq_finsetCard (pair i)).trans ((by decide : ∀ j, (pair j).card = 2) i)
      rw [index_eq_card_div, card, DihedralGroup.nat_card]
      decide
  · rintro ⟨_,no⟩
    obtain ⟨i,k⟩ := point (3 : Fin 4)
    change P.index = 4 at i
    apply no
    rw [i]
    exact ⟨(QuotientGroup.quotientMulEquivOfEq k).trans QuotientGroup.quotientBot⟩
  · apply small
    · intro hn
      exact (by decide : v * c * v⁻¹ ∉ cycles) (hn.conj_mem c (by decide : c ∈ cycles) v)
    · have card : Nat.card T = 3 := (Nat.card_eq_finsetCard cycles).trans (by decide)
      rw [index_eq_card_div, card, nat_card_alternatingGroup, Nat.card_fin]
      decide

#print axioms certificate
end Arche.Developments.ActionsNFactorialSmallIndex.Check08
