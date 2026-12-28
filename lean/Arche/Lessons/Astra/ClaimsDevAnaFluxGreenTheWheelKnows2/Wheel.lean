import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Wheel

noncomputable section

/-- Signed travel, integrating the component of wheel velocity in the
normal direction. Each run supplies this scalar speed along its path. -/
def travel (v : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ u in s..t, v u

/-- The same motion read in decreasing parameter order. -/
theorem backwards (v : ℝ → ℝ) (s t : ℝ) :
    travel v t s = -travel v s t := intervalIntegral.integral_symm _ _

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Wheel
