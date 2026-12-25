import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.MissedPoints.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.nearest.best.three-points`, stated in the section
"Equations that always have a solution".
-/

/-- The sum of the three errors, without signs, of the line `y = c + d x` at the points
`(0, 0)`, `(1, 1)` and `(2, 1)`. -/
def cost (c d : ℝ) : ℝ := |c| + |1 - c - d| + |1 - c - 2 * d|

/-- The claim `m2`. -/
theorem certificate :
    (∀ c d : ℝ, 1 / 2 ≤ cost c d) ∧ cost 0 (1 / 2) = 1 / 2 ∧ cost (1 / 6) (1 / 2) = 2 / 3 := by
  refine ⟨fun c d => ?_, ?_, ?_⟩
  · unfold cost
    linarith [le_abs_self c, le_abs_self (1 - c - d), neg_abs_le (1 - c - 2 * d),
      abs_nonneg c, abs_nonneg (1 - c - 2 * d)]
  · norm_num [cost, abs_of_pos]
  · have h : |(1 : ℝ) - 1 / 6 - 2 * (1 / 2)| = 1 / 6 := by
      rw [abs_of_neg] <;> norm_num
    rw [cost, h]
    norm_num [abs_of_pos]

end Arche.Developments.MissedPoints.Claim2
