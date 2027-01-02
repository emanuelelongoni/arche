import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Split

/-- Write u for the admitted half. -/
theorem four {R : Type*} [CommRing R] (w u : R) (hw : w ^ 2 = -5) (hu : 2 * u = 1) :
    3 = u * (1 + w) * (1 - w) ∧
    7 = u * (3 + w) * (3 - w) ∧
    1 - 2 * w = -u * (1 + w) * (3 + w) ∧
    1 + 2 * w = -u * (1 - w) * (3 - w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination u * hw - 3 * hu
  · linear_combination u * hw - 7 * hu
  · linear_combination u * hw + (2 * w - 1) * hu
  · linear_combination u * hw - (2 * w + 1) * hu

end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Split
