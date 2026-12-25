import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.MissedPoints.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.nearest.best.three-points`, stated in the opening and in
the section "One vector instead of three points".
-/

/-- The sum of the squares of the three errors of the line `y = c + d x` at the points
`(0, 0)`, `(1, 1)` and `(2, 1)`. -/
def cost (c d : ℝ) : ℝ := c ^ 2 + (1 - c - d) ^ 2 + (1 - c - 2 * d) ^ 2

/-- The sum with the squares completed. -/
theorem cost_eq (c d : ℝ) :
    cost c d = 1 / 6 + 3 * ((c - 1 / 6) + (d - 1 / 2)) ^ 2 + 2 * (d - 1 / 2) ^ 2 := by
  unfold cost
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- the sum is least exactly for `c = 1/6`, `d = 1/2`
    (∀ c d : ℝ, (∀ c' d' : ℝ, cost c d ≤ cost c' d') ↔ c = 1 / 6 ∧ d = 1 / 2) ∧
    -- the least sum, and the sum for the line `y = x/2`
    cost (1 / 6) (1 / 2) = 1 / 6 ∧ cost 0 (1 / 2) = 1 / 4 ∧
    -- the best line goes through none of the points `(0, 0)`, `(1, 1)`, `(2, 1)`
    ((0 : ℝ) ≠ 1 / 6 + 1 / 2 * 0 ∧ (1 : ℝ) ≠ 1 / 6 + 1 / 2 * 1 ∧
      (1 : ℝ) ≠ 1 / 6 + 1 / 2 * 2) := by
  refine ⟨fun c d => ⟨fun h => ?_, ?_⟩, by norm_num [cost], by norm_num [cost], by norm_num⟩
  · have h1 := h (1 / 6) (1 / 2)
    rw [cost_eq, cost_eq] at h1
    have hd : (d - 1 / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (d - 1 / 2), sq_nonneg ((c - 1 / 6) + (d - 1 / 2))]
    have hs : ((c - 1 / 6) + (d - 1 / 2)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (d - 1 / 2), sq_nonneg ((c - 1 / 6) + (d - 1 / 2))]
    have hd' := pow_eq_zero_iff two_ne_zero |>.1 hd
    have hs' := pow_eq_zero_iff two_ne_zero |>.1 hs
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ c' d'
    rw [cost_eq, cost_eq]
    nlinarith [sq_nonneg (d' - 1 / 2), sq_nonneg ((c' - 1 / 6) + (d' - 1 / 2))]

end Arche.Developments.MissedPoints.Claim1
