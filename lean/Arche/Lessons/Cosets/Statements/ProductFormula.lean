import Mathlib

namespace Arche.Lessons.Cosets.Statements.ProductFormula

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

private theorem translatedSubsetProduct (H K : Subgroup G) (h : H) :
    (h : G) • (K : Set G) ⊆ (H : Set G) * (K : Set G) := by
  intro x hx
  exact Set.mem_mul.mpr
    ⟨h, h.property, (h : G)⁻¹ * x, (mem_leftCoset_iff (h : G)).mp hx, by simp⟩

private noncomputable def cosetsInProduct (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) ≃
      {C : Set G // (∃ g : G, C = g • (K : Set G)) ∧ C ⊆ (H : Set G) * (K : Set G)} := by
  let f : H ⧸ K.subgroupOf H →
      {C : Set G // (∃ g : G, C = g • (K : Set G)) ∧ C ⊆ (H : Set G) * (K : Set G)} :=
    Quotient.lift
      (fun h : H => ⟨(h : G) • (K : Set G), ⟨h, rfl⟩, translatedSubsetProduct H K h⟩)
      (fun a b hab => Subtype.ext ((leftCoset_eq_iff K).mpr
        ((QuotientGroup.leftRel_apply (s := K.subgroupOf H)).mp hab)))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro eq
    exact QuotientGroup.eq.mpr ((leftCoset_eq_iff K).mp (congrArg Subtype.val eq))
  · rintro ⟨C, ⟨g, rfl⟩, hC⟩
    obtain ⟨h, hh, k, hk, heq⟩ := Set.mem_mul.mp (hC (mem_own_leftCoset K.toSubmonoid g))
    refine ⟨QuotientGroup.mk (⟨h, hh⟩ : H), Subtype.ext ((leftCoset_eq_iff K).mpr ?_)⟩
    change h⁻¹ * g ∈ K
    simpa [← heq] using hk

/-- Source: grp.cosets.product-formula. The subgroup `K.subgroupOf H` is the intersection
viewed inside `H`. Its relative index is the cardinality of the left-coset quotient,
including when infinite. -/
theorem productFormula (H K : Subgroup G) :
    (∀ x : G, x ∈ (H : Set G) * (K : Set G) ↔ ∃ h : H, x ∈ (h : G) • (K : Set G)) ∧
    (∃ e : (H ⧸ K.subgroupOf H) ≃
        {C : Set G // (∃ g : G, C = g • (K : Set G)) ∧ C ⊆ (H : Set G) * (K : Set G)},
      ∀ h : H, (e (QuotientGroup.mk h)).val = (h : G) • (K : Set G)) ∧
    Cardinal.mk {C : Set G // (∃ g : G, C = g • (K : Set G)) ∧
      C ⊆ (H : Set G) * (K : Set G)} = Cardinal.mk (H ⧸ K.subgroupOf H) ∧
    (Finite H → Finite K →
      ((H : Set G) * (K : Set G)).ncard =
        Nat.card H * Nat.card K / Nat.card (H ⊓ K : Subgroup G) ∧
      (H ⊓ K = ⊥ → ((H : Set G) * (K : Set G)).ncard = Nat.card H * Nat.card K)) := by
  let e := cosetsInProduct H K
  refine ⟨?_, ⟨e, fun h => rfl⟩, Cardinal.mk_congr e.symm, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      exact ⟨⟨h, hh⟩, mem_leftCoset h hk⟩
    · rintro ⟨h, hx⟩
      exact translatedSubsetProduct H K h hx
  · intro finiteH finiteK
    let : Finite H := finiteH
    let : Finite K := finiteK
    have formula := (productCountByCosets H K).2
    exact ⟨formula, fun h => by simpa [h, Subgroup.card_bot] using formula⟩

end Arche.Lessons.Cosets.Statements.ProductFormula
