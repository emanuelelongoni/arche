import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finite.Perm
namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check09
open Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open MulAction
variable {G : Type*} [Group G]

universe u
def Has (G : Type u) [Group G] (n : ℕ) :=
  ∃ (X : Type u) (_ : MulAction G X), Nat.card X = n ∧
    IsPretransitive G X ∧ (toPermHom G X).ker = ⊥

lemma s1 (H : Subgroup G) (core : H.normalCore = ⊥) :
    IsPretransitive G (G ⧸ H) ∧ (toPermHom G (G ⧸ H)).ker = ⊥ :=
  ⟨inferInstance,H.normalCore_eq_ker.symm.trans core⟩

lemma s2 (G : Type*) [Group G] {X : Type*} [MulAction G X] [IsPretransitive G X]
    (x : X) (faith : (toPermHom G X).ker = ⊥) :
    (stabilizer G x).index = Nat.card X ∧ (stabilizer G x).normalCore = ⊥ ∧
    Function.Bijective (ofQuotientStabilizer G x) ∧
    ∀ g : G, ∀ q, ofQuotientStabilizer G x (g • q) = g • ofQuotientStabilizer G x q := by
  have bij : Function.Bijective (ofQuotientStabilizer G x) := by
    refine ⟨injective_ofQuotientStabilizer G x,fun y => ?_⟩
    obtain ⟨g,rfl⟩ := exists_smul_eq G x y
    exact ⟨↑g,rfl⟩
  have e : (stabilizer G x).normalCore = (toPermHom G X).ker := by
    rw [Subgroup.normalCore_eq_ker]
    ext g
    simp only [MonoidHom.mem_ker, Perm.ext_iff, toPermHom_apply, toPerm_apply, Perm.one_apply]
    constructor
    · intro h y
      obtain ⟨q,rfl⟩ := bij.2 y
      rw [← ofQuotientStabilizer_smul, h]
    · intro h q
      apply bij.1
      rw [ofQuotientStabilizer_smul,h]
  exact ⟨Nat.card_congr (Equiv.ofBijective _ bij),e.trans faith,bij,ofQuotientStabilizer_smul G x⟩

theorem s3 (G : Type u) [Group G] (n : ℕ) (hn : 0 < n) :
    Has G n ↔ ∃ H : Subgroup G, H.index = n ∧ H.normalCore = ⊥ := by
  constructor
  · rintro ⟨X,act,h,tr,f⟩
    have ne : Nonempty X := (Nat.card_pos_iff.mp (h.symm ▸ hn)).1
    obtain ⟨x⟩ := ne
    exact ⟨_,(s2 G x f).1.trans h,(s2 G x f).2.1⟩
  · rintro ⟨H,h,c⟩
    exact ⟨G ⧸ H,inferInstance,h,s1 H c⟩

abbrev S := Perm (Fin 3)
lemma size : Nat.card S = 6 := by rw [Nat.card_perm,Nat.card_fin]; rfl

theorem certificate :
    ¬ Has S 1 ∧ ¬ Has S 2 ∧ Has S 3 ∧ ¬ Has S 4 ∧ Has S 6 := by
  have bound (n : ℕ) (hn : 0 < n) (h : Has S n) : 6 ≤ n.factorial ∧ n ∣ 6 := by
    obtain ⟨H,idx,_⟩ := (s3 S n hn).mp h
    obtain ⟨X,act,hx,tr,f⟩ := h
    have : Finite X := Nat.finite_of_card_ne_zero (hx.trans_ne hn.ne')
    have le := Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff _).mp f)
    rw [size,Nat.card_perm,hx] at le
    exact ⟨le,idx ▸ size ▸ H.index_dvd_card⟩
  refine ⟨fun h => (by decide : ¬ 6 ≤ Nat.factorial 1) (bound 1 (by decide) h).1,
    fun h => (by decide : ¬ 6 ≤ Nat.factorial 2) (bound 2 (by decide) h).1,?_,
    fun h => (by decide : ¬ 4 ∣ 6) (bound 4 (by decide) h).2,?_⟩
  · refine ⟨Fin 3,inferInstance,Nat.card_fin _,inferInstance,?_⟩
    exact bot_unique fun g h => Equiv.ext fun i => DFunLike.congr_fun
      (show toPermHom S (Fin 3) g = 1 from h) i
  · exact (s3 S 6 (by decide)).mpr ⟨⊥,Subgroup.index_bot.trans size,
      bot_unique (Subgroup.normalCore_le _)⟩
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check09
