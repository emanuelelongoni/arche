import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.PointsWithoutOrigin.Claim1

/-!
Certificate for the claim `m1` of `dev.grp.actions.torsor.points-without-origin`, stated in the
opening.
-/

/-- The passage from Celsius to Fahrenheit. -/
noncomputable def F (x : ℝ) : ℝ := 9 / 5 * x + 32

/-- The claim `m1`. -/
theorem certificate :
    F 10 = 50 ∧ F 20 = 68 ∧
    -- the sum of the temperatures, 30, goes to 86, and this is not the sum 118 of 50 and 68
    F 30 = 86 ∧ (50 : ℝ) + 68 = 118 ∧ F 30 ≠ 50 + 68 ∧
    -- the mean, 15, goes to 59, which is the mean of 50 and 68
    F 15 = 59 ∧ (59 : ℝ) = (50 + 68) / 2 := by
  unfold F
  norm_num

end Arche.Developments.PointsWithoutOrigin.Claim1
