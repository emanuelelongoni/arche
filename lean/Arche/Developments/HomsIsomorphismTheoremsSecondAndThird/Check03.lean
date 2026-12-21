import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check03
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open DihedralGroup QuotientGroup
abbrev D := DihedralGroup 4
abbrev C := Multiplicative (ZMod 4)
abbrev S := Equiv.Perm (Fin 3)
def a : C := Multiplicative.ofAdd 1

-- HN/N as the image of H in G/N.
def copy {G : Type} [Group G] (H N : Subgroup G) [N.Normal] :=
  Nonempty (H ≃* ((mk' N).comp H.subtype).range)

lemma criterion {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal] :
    copy H N ↔ ∀ x ∈ H, x ∈ N → x = 1 := by
  let f := (mk' N).comp H.subtype
  constructor
  · rintro ⟨e⟩ x hx hn
    have inj : Function.Injective f.rangeRestrict :=
      (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr f.rangeRestrict_surjective
    have eq : f.rangeRestrict ⟨x,hx⟩ = f.rangeRestrict 1 := by
      rw [map_one]
      exact Subtype.ext ((eq_one_iff x).mpr hn)
    exact congrArg Subtype.val (inj eq)
  · intro h
    refine ⟨MulEquiv.ofBijective f.rangeRestrict ⟨?_, f.rangeRestrict_surjective⟩⟩
    intro x y he
    have hd : (x : G)⁻¹ * y ∈ N := QuotientGroup.eq.mp (congrArg Subtype.val he)
    exact Subtype.ext (inv_mul_eq_one.mp (h _ (H.mul_mem (H.inv_mem x.property) y.property) hd))

open AddSubgroup in
theorem certificate :
    (∀ H : Subgroup S, (H : Set S) = ↑({1, Equiv.swap 0 1} : Finset S) →
      copy H (alternatingGroup (Fin 3))) ∧
    (∀ N : Subgroup C, (N : Set C) = ↑({1,a^2} : Finset C) → ¬ copy ⊤ N) ∧
    (∀ (H R N : Subgroup D) [N.Normal], (H : Set D) = ↑({1,sr 0} : Finset D) →
      (R : Set D) = ↑({1,r 1,r 2,r 3} : Finset D) →
      (N : Set D) = ↑({1,r 2} : Finset D) → copy H N ∧ ¬ copy R N) ∧
    (let H := zmultiples (2 : ℤ)
     let N := zmultiples (3 : ℤ)
     H ⊔ N = ⊤ ∧ Nat.card (ℤ ⧸ N) = 3 ∧ Infinite H ∧ ¬Nonempty (H ≃+ ℤ ⧸ N)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H h
    rw [criterion]
    intro x hx
    change x ∈ (H : Set S) at hx
    rw [h] at hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fun _ => rfl
    · exact fun he => False.elim ((by decide : (Equiv.swap 0 1 : S).sign ≠ 1) he)
  · intro N n
    rw [criterion]
    intro h
    have hn : a^2 ∈ (N : Set C) := by rw [n]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (by decide : a^2 ≠ 1) (h _ trivial hn)
  · intro H R N _ h rr n
    rw [criterion, criterion]
    change (∀ x ∈ (H : Set D), x ∈ (N : Set D) → x = 1) ∧
      ¬ (∀ x ∈ (R : Set D), x ∈ (N : Set D) → x = 1)
    rw [h,rr,n]
    simp only [Finset.mem_coe]
    constructor
    · decide
    · intro he
      exact (by decide : (r 2 : D) ≠ 1) (he (r 2) (by decide) (by decide))
  · intro H N
    have card : Nat.card (ℤ ⧸ N) = 3 := Int.index_zmultiples _
    have inf : Infinite H := by
      let f : ℤ → H := fun x => ⟨2*x, Int.mem_zmultiples_iff.mpr (dvd_mul_right _ _)⟩
      apply Infinite.of_injective f
      intro x y he
      have eq : 2*x = 2*y := congrArg Subtype.val he
      omega
    refine ⟨?_, card, inf, ?_⟩
    · apply top_unique
      intro x _
      exact AddSubgroup.mem_sup.mpr ⟨2*(-x), Int.mem_zmultiples_iff.mpr (dvd_mul_right _ _),
        3*x, Int.mem_zmultiples_iff.mpr (dvd_mul_right _ _), by omega⟩
    · rintro ⟨e⟩
      have eq := Nat.card_congr e.toEquiv
      rw [card, Nat.card_eq_zero_of_infinite] at eq
      contradiction
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check03
