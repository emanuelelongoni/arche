import Arche.Lessons.Cosets.ProductThroughTransversals

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.CoprimeCriterion

open scoped Pointwise

variable {G : Type*} [Group G]

/-- `G` is the internal direct product of its subgroups `H` and `K`. -/
structure IsInternalDirectProduct (H K : Subgroup G) : Prop where
  left_normal : H.Normal
  right_normal : K.Normal
  product : (H : Set G) * (K : Set G) = Set.univ
  meet : (H : Set G) ∩ (K : Set G) = {1}

/-- `grp.products.coprime-normal-subgroups.proof-lagrange-on-intersection`: in a finite group, two
normal subgroups of coprime orders whose product is the order of the group make the group their
internal direct product. -/
theorem coprime_criterion [Finite G] (H K : Subgroup G) (hH : H.Normal) (hK : K.Normal)
    (coprime : (Nat.card H).Coprime (Nat.card K)) (order : Nat.card H * Nat.card K = Nat.card G) :
    IsInternalDirectProduct H K := by
  -- Lagrange's theorem, applied to the intersection
  have one : Nat.card (H ⊓ K : Subgroup G) = 1 :=
    Nat.eq_one_of_dvd_coprimes coprime (Subgroup.card_dvd_of_le inf_le_left)
      (Subgroup.card_dvd_of_le inf_le_right)
  -- the product formula
  have size : Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card G := by
    have formula := Cosets.ProductThroughTransversals.productCard H K
    rwa [one, mul_one, order] at formula
  refine ⟨hH, hK, ?_, ?_⟩
  · apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, ← size, Nat.card_coe_set_eq]
  · rw [← Subgroup.coe_inf, Subgroup.eq_bot_of_card_eq _ one, Subgroup.coe_bot]

end Arche.Lessons.GroupProofs.ProductsDirect2.CoprimeCriterion
