import Mathlib

namespace Arche.Lessons.Cosets.Statements.CosetMultiplicationWellDefined

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem cosetMultiplicationSpecialCaseForcesNormal (H : Subgroup G)
    (test : ∀ h ∈ H, ∀ b : G, b • (H : Set G) = (h * b) • (H : Set G)) :
    H.Normal where
  conj_mem h hh g := by
    have mem := (leftCoset_eq_iff H).mp (test h hh g⁻¹)
    simpa only [inv_inv, mul_assoc] using mem

/-- Source: grp.cosets.coset-multiplication-well-defined. -/
theorem cosetMultiplicationWellDefined (H : Subgroup G) :
    ((∀ a a' b b' : G, a • (H : Set G) = a' • (H : Set G) →
      b • (H : Set G) = b' • (H : Set G) →
      (a * b) • (H : Set G) = (a' * b') • (H : Set G)) ↔ H.Normal) ∧
    ((∀ h ∈ H, ∀ b : G, b • (H : Set G) = (h * b) • (H : Set G)) → H.Normal) := by
  refine ⟨⟨?_, ?_⟩, cosetMultiplicationSpecialCaseForcesNormal H⟩
  · intro well
    apply cosetMultiplicationSpecialCaseForcesNormal H
    intro h hh b
    have eq : (1 : G) • (H : Set G) = h • (H : Set G) :=
      (leftCoset_eq_iff H).mpr (by simpa using hh)
    simpa only [one_mul] using well 1 h b b eq rfl
  · intro normal a a' b b' ea eb
    let := normal
    exact (leftCoset_eq_iff H).mpr (QuotientGroup.eq.mp (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.eq.mpr ((leftCoset_eq_iff H).mp ea),
        QuotientGroup.eq.mpr ((leftCoset_eq_iff H).mp eb)]))

end Arche.Lessons.Cosets.Statements.CosetMultiplicationWellDefined
