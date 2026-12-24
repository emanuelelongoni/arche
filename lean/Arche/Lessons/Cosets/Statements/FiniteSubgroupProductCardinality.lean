import Mathlib
import Arche.Lessons.Cosets.SubgroupProducts

namespace Arche.Lessons.Cosets.Statements.FiniteSubgroupProductCardinality

open Arche.Lessons.Cosets.SubgroupProducts (cosetsInProductByIntersection)

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

theorem productCountByCosets (H K : Subgroup G) [Finite H] [Finite K] :
    ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K ∧
    ((H : Set G) * (K : Set G)).ncard =
      Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) := by
  have blocks : ((H : Set G) * (K : Set G)).ncard =
      Nat.card K * Nat.card (H ⧸ K.subgroupOf H) := by
    change Nat.card ↥((H : Set G) * (K : Set G)) = _
    rw [Subgroup.card_mul_eq_card_subgroup_mul_card_quotient,
      Nat.card_congr (cosetsInProductByIntersection H K).symm]
  let e : ↥(K.subgroupOf H) ≃ ↥(H ⊓ K : Subgroup G) :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
      fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have lagrange := Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf H)
  rw [Nat.card_congr e] at lagrange
  have count : ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
    rw [blocks, mul_assoc, ← lagrange, mul_comm]
  let : Finite (H ⊓ K : Subgroup G) := Finite.of_equiv _ e
  exact ⟨count, by rw [← count, Nat.mul_div_cancel _ Nat.card_pos]⟩

/-- Source: grp.cosets.finite-subgroup-product-cardinality. -/
theorem finiteSubgroupProductCardinality (H K : Subgroup G) [Finite H] [Finite K] :
    ((H : Set G) * (K : Set G)).ncard =
      Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) ∧
    (H ⊓ K = ⊥ → ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K) := by
  have formula := (productCountByCosets H K).2
  exact ⟨formula, fun h => by simpa [h, Subgroup.card_bot] using formula⟩

end Arche.Lessons.Cosets.Statements.FiniteSubgroupProductCardinality
