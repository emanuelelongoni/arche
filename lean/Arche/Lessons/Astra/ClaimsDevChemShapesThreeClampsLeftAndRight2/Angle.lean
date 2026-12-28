import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Angle
-- Variables are shares of a unit sample. The last two equations give
-- the same shares in parts per hundred.
theorem certificate (right left : ℝ) :
    (right + left = 1 ∧ 152 * right - 152 * left = 76) ↔
    (right = 3/4 ∧ left = 1/4 ∧ 100 * right = 75 ∧ 100 * left = 25) := by
  constructor
  · rintro ⟨sum,angle⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,_,_⟩
    norm_num
end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight2.Angle
