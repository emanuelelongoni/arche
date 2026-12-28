import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Wheel

noncomputable section

/-- Signed travel, integrating the component of wheel velocity in the
normal direction. Each run supplies this scalar speed along its path. -/
def travel (v : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ u in s..t, v u

/-- The same motion read in decreasing parameter order. -/
theorem backwards (v : ℝ → ℝ) (s t : ℝ) :
    travel v t s = -travel v s t := intervalIntegral.integral_symm _ _

/-- Apply the outside-pole formula and the area conversion for a similarity. -/
theorem read_the_wheel (v : ℝ → ℝ) (s t rod scale mapArea lakeArea : ℝ)
    (outside : mapArea = rod * travel v s t)
    (similarity : lakeArea = scale^2 * mapArea)
    (length : rod = 20) (reading : travel v s t = 3) (ratio : scale = 2) :
    mapArea = 60 ∧ lakeArea = 240 := by
  rw [similarity, outside, length, reading, ratio]
  norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Wheel
