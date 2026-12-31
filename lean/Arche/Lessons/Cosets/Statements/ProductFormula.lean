import Mathlib
import Arche.Lessons.Cosets.Statements.FiniteSubgroupProductCardinality
import Arche.Lessons.Cosets.SubgroupProducts

namespace Arche.Lessons.Cosets.Statements.ProductFormula

open Arche.Lessons.Cosets.Statements.FiniteSubgroupProductCardinality (productCountByCosets)
open Arche.Lessons.Cosets.SubgroupProducts (cosetsInProductByIntersection)

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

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
viewed inside `H`. The index of this intersection in `H` is given as `Cardinal.mk` of the left-coset quotient, which
keeps infinite cardinals; `Subgroup.relIndex` would be zero for them. -/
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
