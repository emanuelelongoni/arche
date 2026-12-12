import Mathlib

namespace Arche.Lessons.Cosets.Statements.FactorisationCriterion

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


private theorem reverseFactorisation (H K : Subgroup G)
    (h : (H : Set G) * (K : Set G) = Set.univ) :
    (K : Set G) * (H : Set G) = Set.univ := by
  calc
    _ = ((H : Set G) * (K : Set G))⁻¹ := by rw [mul_inv_rev]; simp
    _ = _ := by rw [h, Set.inv_univ]

/-- Source: grp.cosets.factorisation-criterion. -/
theorem factorisationCriterion (H K : Subgroup G) :
    ((H : Set G) * (K : Set G) = Set.univ ↔ (K : Set G) * (H : Set G) = Set.univ) ∧
    (Finite G →
      (((H : Set G) * (K : Set G) = Set.univ ↔
        Nat.card H * Nat.card K = Nat.card G * Nat.card (H ⊓ K : Subgroup G)) ∧
       ((K : Set G) * (H : Set G) = Set.univ ↔
        Nat.card H * Nat.card K = Nat.card G * Nat.card (H ⊓ K : Subgroup G)))) := by
  have swap := Iff.intro (reverseFactorisation H K) (reverseFactorisation K H)
  refine ⟨swap, fun finiteG => ?_⟩
  let : Finite G := finiteG
  have count : (H : Set G) * (K : Set G) = Set.univ ↔
      Nat.card H * Nat.card K = Nat.card G * Nat.card (H ⊓ K : Subgroup G) := by
    rw [← (productCountByCosets H K).1]
    have pos : 0 < Nat.card (H ⊓ K : Subgroup G) := Nat.card_pos
    rw [mul_left_inj' pos.ne']
    constructor
    · intro h
      rw [h, Set.ncard_univ]
    · intro h
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [h, Set.ncard_univ]
  exact ⟨count, swap.symm.trans count⟩

end Arche.Lessons.Cosets.Statements.FactorisationCriterion
