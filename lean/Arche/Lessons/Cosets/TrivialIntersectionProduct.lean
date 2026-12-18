import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

namespace Arche.Lessons.Cosets.TrivialIntersectionProduct

open scoped Pointwise

/-- `grp.cosets.trivial-intersection-product-size` via
`grp.cosets.trivial-intersection-product-size.proof-overlap-of-size-one`. -/
theorem card_product_of_trivial_intersection {G : Type*} [Group G]
    (H K : Subgroup G) [Finite H] [Finite K] (trivial : H ⊓ K = ⊥) :
    ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K := by
  have count : Nat.card H * Nat.card K =
      ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) :=
    (SubgroupProducts.productCountByMultiplicationFibres H K).1
  have overlap : Nat.card (H ⊓ K : Subgroup G) = 1 := by
    rw [trivial, Subgroup.card_bot]
  have substitute : ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K := by
    rw [overlap, mul_one] at count
    exact count.symm
  exact substitute

end Arche.Lessons.Cosets.TrivialIntersectionProduct
