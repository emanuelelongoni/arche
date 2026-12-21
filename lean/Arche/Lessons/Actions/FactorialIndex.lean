import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Fintype.Pigeonhole

namespace Arche.Lessons.Actions.FactorialIndex
open MulAction Subgroup Equiv
variable {G : Type*} [Group G]

def TransitiveImage {X : Type*} (f : G →* Perm X) :=
  ∀ x y : X, ∃ g : G, f g x = y

theorem arbitrary (H : Subgroup G) :
    let f := toPermHom G (G ⧸ H)
    (∀ g : G, g ∈ H.normalCore ↔ ∀ x : G ⧸ H, g • x = x) ∧
    f.ker = H.normalCore ∧ H.normalCore.Normal ∧ H.normalCore ≤ H ∧
    Nonempty ((G ⧸ H.normalCore) ≃* f.range) ∧ TransitiveImage f := by
  intro f
  have s1 (g : G) : g ∈ H.normalCore ↔ ∀ x : G ⧸ H, g • x = x := by
    rw [QuotientGroup.forall_mk]
    have fix (a : G) : g • (a : G ⧸ H) = ↑a ↔ a⁻¹ * g * a ∈ H := by
      change ((↑(g*a) : G ⧸ H) = ↑a) ↔ _
      rw [eq_comm, QuotientGroup.eq, mul_assoc]
    simp only [fix]
    exact ⟨fun h a => by simpa using h a⁻¹, fun h a => by simpa using h a⁻¹⟩
  have s2 : f.ker = H.normalCore := by
    ext g
    rw [MonoidHom.mem_ker, Perm.ext_iff, s1]
    rfl
  have s3 : H.normalCore.Normal := s2 ▸ f.normal_ker
  refine ⟨s1, s2, s3, H.normalCore_le, ?_, ?_⟩
  · -- s4
    exact ⟨(QuotientGroup.quotientMulEquivOfEq s2.symm).trans
      (QuotientGroup.quotientKerEquivRange f)⟩
  · intro x y
    exact exists_smul_eq G x y

def Numbered (H : Subgroup G) (n : ℕ) :=
  ∃ (b : (G ⧸ H) ≃ Fin n) (ψ : G →* Perm (Fin n)),
    (∀ g x, ψ g (b x) = b (g • x)) ∧ ψ.ker = H.normalCore ∧ TransitiveImage ψ ∧
    Nonempty ((G ⧸ H.normalCore) ≃* ψ.range) ∧ H.normalCore.index = Nat.card ψ.range

theorem numbered (H : Subgroup G) [H.FiniteIndex] {n : ℕ} (hn : H.index = n) :
    Numbered H n := by
  -- s5
  classical
  obtain ⟨_, hk, _, _, _, ht⟩ := arbitrary H
  let f := toPermHom G (G ⧸ H)
  let _ := Fintype.ofFinite (G ⧸ H)
  let b := Fintype.equivFinOfCardEq (α := G ⧸ H) (show Fintype.card (G ⧸ H) = n by
    rw [← Nat.card_eq_fintype_card]; exact hn)
  let ψ : G →* Perm (Fin n) :=
    { toFun := fun g => b.permCongr (f g)
      map_one' := by ext i; simp
      map_mul' := by intros; ext i; simp }
  have eq (g : G) (x : G ⧸ H) : ψ g (b x) = b (g • x) := by
    change b (f g (b.symm (b x))) = _
    rw [b.symm_apply_apply]; rfl
  have ker : ψ.ker = H.normalCore := by
    rw [← hk]
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← map_one ψ, ← map_one (toPermHom G (G ⧸ H))]
    exact b.permCongr.injective.eq_iff
  refine ⟨b, ψ, eq, ker, ?_, ?_, by rw [← ker, index_ker]⟩
  · intro i j
    obtain ⟨x,rfl⟩ := b.surjective i
    obtain ⟨y,rfl⟩ := b.surjective j
    obtain ⟨g,hg⟩ := ht x y
    exact ⟨g, (eq g x).trans (congrArg b hg)⟩
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivRange ψ)⟩

theorem act (H : Subgroup G) :
    let f := toPermHom G (G ⧸ H)
    (∀ g : G, g ∈ H.normalCore ↔ ∀ x : G ⧸ H, g • x = x) ∧
    f.ker = H.normalCore ∧ H.normalCore.Normal ∧ H.normalCore ≤ H ∧
    Nonempty ((G ⧸ H.normalCore) ≃* f.range) ∧ TransitiveImage f ∧
    (H.FiniteIndex → Numbered H H.index ∧ H.normalCore.FiniteIndex ∧
      H.index ∣ H.normalCore.index ∧ H.normalCore.index ∣ H.index.factorial ∧
      H.normalCore.relIndex H ∣ (H.index - 1).factorial) := by
  obtain ⟨a,b,c,d,e,t⟩ := arbitrary H
  refine ⟨a,b,c,d,e,t,fun hi => ?_⟩
  have s5 := numbered H rfl
  obtain ⟨_, ψ, _, _, _, _, h⟩ := numbered H rfl
  have s6 : H.normalCore.index ∣ H.index.factorial := by
    rw [h]
    simpa only [Nat.card_perm, Nat.card_fin] using card_subgroup_dvd_card ψ.range
  have s7 := relIndex_mul_index d
  refine ⟨s5, ⟨ne_zero_of_dvd_ne_zero (Nat.factorial_pos _).ne' s6⟩,
    dvd_of_mul_left_eq _ s7, s6, ?_⟩
  -- s8
  apply Nat.dvd_of_mul_dvd_mul_left H.index_pos
  rwa [mul_comm H.index, s7, Nat.mul_factorial_pred H.index_pos.ne']

theorem other (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index - 1).factorial := by
  classical
  by_cases h : H.index = 1
  · -- s1
    have := normal_of_index_eq_one h
    rw [H.normalCore_eq_self, relIndex_self]
    exact one_dvd _
  -- s2
  let _ := Fintype.ofFinite (G ⧸ H)
  let o : G ⧸ H := ↑(1 : G)
  let Y := {x : G ⧸ H // x ≠ o}
  have base (g : H) : (g : G) • o = o := by
    change ((↑((g : G)*1) : G ⧸ H) = ↑(1 : G))
    rw [eq_comm, QuotientGroup.eq]
    simp
  have keep (g : H) (x : Y) : (g : G) • x.val ≠ o :=
    fun e => x.property ((MulAction.injective (g : G)) (e.trans (base g).symm))
  let ρ : H →* Perm Y :=
    { toFun := fun g =>
        { toFun := fun x => ⟨_,keep g x⟩
          invFun := fun x => ⟨_,keep g⁻¹ x⟩
          left_inv := by intro x; apply Subtype.ext; exact inv_smul_smul (g : G) x.val
          right_inv := by intro x; apply Subtype.ext; exact smul_inv_smul (g : G) x.val }
      map_one' := by ext x; exact one_smul G x.val
      map_mul' := by intros g k; ext x; exact mul_smul (g : G) (k : G) x.val }
  have s3 : ρ.ker = H.normalCore.subgroupOf H := by
    ext g
    rw [MonoidHom.mem_ker, Perm.ext_iff, mem_subgroupOf, (arbitrary H).1]
    constructor
    · intro hg x
      by_cases hx : x = o
      · exact hx.symm ▸ base g
      exact congrArg Subtype.val (hg ⟨x,hx⟩)
    · intro hg x
      exact Subtype.ext (hg x.val)
  -- s4
  have size : Nat.card Y = H.index - 1 := by
    change Nat.card {x : G ⧸ H // ¬ x = o} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      index_eq_card, Nat.card_eq_fintype_card]
  have iso := QuotientGroup.quotientKerEquivRange ρ
  -- s5
  rw [relIndex, ← s3, index_eq_card, Nat.card_congr iso.toEquiv, ← size, ← Nat.card_perm]
  exact card_subgroup_dvd_card _

theorem primeIndex (H : Subgroup G) [H.FiniteIndex] :
    Numbered H H.index ∧ H.normalCore.index = H.index * H.normalCore.relIndex H ∧
    H.normalCore.relIndex H ∣ (H.index - 1).factorial ∧
    (H.normalCore.index = H.index ↔ H.Normal) := by
  have s1 := numbered H rfl
  have s2 := relIndex_mul_index H.normalCore_le
  have s3 : H.normalCore.index = H.index ↔ H = H.normalCore := by
    constructor
    · intro e
      apply le_antisymm _ H.normalCore_le
      apply relIndex_eq_one.mp
      exact Nat.eq_of_mul_eq_mul_right H.index_pos (by rw [s2, e, one_mul])
    · intro e
      exact congrArg Subgroup.index e.symm
  have s4 : H = H.normalCore ↔ H.Normal :=
    ⟨fun e => e.symm ▸ H.normalCore_normal, fun _ => H.normalCore_eq_self.symm⟩
  exact ⟨s1, by rw [mul_comm, s2], other H, s3.trans s4⟩

theorem three (H : Subgroup G) (hi : H.index = 3) (hn : ¬ H.Normal) :
    Nonempty ((G ⧸ H.normalCore) ≃* Perm (Fin 3)) ∧
    ∃ K : Subgroup G, K.Normal ∧ K.index = 2 := by
  have : H.FiniteIndex := ⟨by omega⟩
  -- s1
  obtain ⟨_, ψ, _, ker, _, _, size⟩ := numbered H hi
  obtain ⟨_,_,_,_,_,_,fin⟩ := act H
  obtain ⟨_,_,d,m,_⟩ := fin inferInstance
  rw [hi] at d m
  have pos := Nat.pos_of_dvd_of_pos m (Nat.factorial_pos _)
  have bound := Nat.le_of_dvd (Nat.factorial_pos _) m
  change _ ≤ 6 at bound
  have s1 : H.normalCore.index = 3 ∨ H.normalCore.index = 6 := by omega
  have s2 : H.normalCore.index ≠ 3 := fun e =>
    hn ((primeIndex H).2.2.2.mp (e.trans hi.symm))
  have top : ψ.range = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [← size, s1.resolve_left s2, Nat.card_perm, Nat.card_fin]
    rfl
  have onto := MonoidHom.range_eq_top.mp top
  -- s3
  refine ⟨⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ onto)⟩, ?_⟩
  let σ := Perm.sign.comp ψ
  have s4 : Function.Surjective σ := (Perm.sign_surjective (Fin 3)).comp onto
  -- s5
  refine ⟨σ.ker, inferInstance, ?_⟩
  rw [index_ker, σ.range_eq_top_of_surjective s4, card_top, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

def Fits (G : Type*) [Group G] (n : ℕ) :=
  ∃ P : Subgroup (Perm (Fin n)), Nonempty (G ≃* P)

theorem criterion (H : Subgroup G) [H.FiniteIndex] (hp : H ≠ ⊤) :
    (¬ Fits G H.index → H.normalCore.Normal ∧ H.normalCore ≠ ⊥ ∧
      H.normalCore ≠ ⊤ ∧ ¬ IsSimpleGroup G) ∧
    (Infinite G ∨ (Finite G ∧ ¬ Nat.card G ∣ H.index.factorial) ∨
      H.index.factorial < Nat.card G → ¬ Fits G H.index) := by
  have s1 : H.normalCore ≠ ⊤ := fun e => hp (top_unique (e ▸ H.normalCore_le))
  have s2 (no : ¬ Fits G H.index) : H.normalCore ≠ ⊥ := by
    intro e
    obtain ⟨_, ψ, _, _, _, ⟨iso⟩, _⟩ := numbered H rfl
    exact no ⟨ψ.range, ⟨(QuotientGroup.quotientBot (G := G)).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq e.symm).trans iso)⟩⟩
  refine ⟨fun no => ⟨inferInstance, s2 no, s1, ?_⟩, ?_⟩
  · -- s4
    intro hs
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).elim (s2 no) s1
  · -- s3
    rintro cases ⟨P, ⟨e⟩⟩
    have d := P.card_subgroup_dvd_card
    rw [← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin] at d
    rcases cases with inf | ⟨_,bad⟩ | gt
    · exact (Nat.pos_of_dvd_of_pos d (Nat.factorial_pos _)).ne' (Nat.card_eq_zero_of_infinite)
    · exact bad d
    · exact gt.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) d)

theorem powers (H : Subgroup G) [H.FiniteIndex] (g : G) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ H.index ∧ g ^ k ∈ H) ∧ g ^ H.index.factorial ∈ H.normalCore := by
  constructor
  · -- s1
    let _ := Fintype.ofFinite (G ⧸ H)
    let f : Fin (H.index+1) → G ⧸ H := fun i => ↑(g ^ i.val)
    obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← index_eq_card]; omega)
    have diff (a b : Fin (H.index+1)) (lt : a < b) (eq : f a = f b) :
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ H.index ∧ g ^ k ∈ H := by
      refine ⟨b.val-a.val, by omega, by omega, ?_⟩
      have m : (g ^ a.val)⁻¹ * g ^ b.val ∈ H := QuotientGroup.eq.mp eq
      have eqb : g ^ b.val = g ^ a.val * g ^ (b.val-a.val) := by
        rw [← pow_add, Nat.add_sub_of_le (show a.val ≤ b.val from lt.le)]
      rw [eqb] at m
      simpa [pow_add] using m
    exact (lt_or_gt_of_ne ne).elim (fun h => diff i j h e) (fun h => diff j i h e.symm)
  · -- s2
    obtain ⟨_,_,_,_,_,_,fin⟩ := act H
    have d : Nat.card (G ⧸ H.normalCore) ∣ H.index.factorial := (fin inferInstance).2.2.2.1
    -- s3
    have p := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard
      (QuotientGroup.mk' H.normalCore g)).trans d)
    rw [← map_pow] at p
    exact (QuotientGroup.eq_one_iff _).mp p

#print axioms act
#print axioms other
#print axioms three
#print axioms criterion
#print axioms powers
#print axioms primeIndex

end Arche.Lessons.Actions.FactorialIndex
