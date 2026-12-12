import Mathlib

namespace Arche.Lessons.Cosets.Statements.FiniteSubgroupProductCardinality

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private noncomputable def cosetsInProductByIntersection (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃ ((H : Set G).image (QuotientGroup.mk : G → G ⧸ K)) := by
  let f : H ⧸ K.subgroupOf H → ((H : Set G).image (QuotientGroup.mk : G → G ⧸ K)) :=
    Quotient.lift (fun h : H => ⟨(h.val : G ⧸ K), h.val, h.property, rfl⟩)
      (fun a b hab => by
        apply Subtype.ext
        apply QuotientGroup.eq.mpr
        exact (QuotientGroup.leftRel_apply (s := K.subgroupOf H)).mp hab)
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro eq
    apply QuotientGroup.eq.mpr
    have eq' : (QuotientGroup.mk (s := K) _) = QuotientGroup.mk _ :=
      congrArg Subtype.val eq
    exact (QuotientGroup.eq (s := K)).mp eq'
  · rintro ⟨q, h, hh, rfl⟩
    exact ⟨QuotientGroup.mk (⟨h, hh⟩ : H), rfl⟩

private theorem productCountByCosets (H K : Subgroup G) [Finite H] [Finite K] :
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
