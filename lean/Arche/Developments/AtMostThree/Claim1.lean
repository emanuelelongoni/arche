import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.AtMostThree.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.nearest.length.at-most-three`, stated in the opening.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- 3 is the largest value of `x + 2y + 2z` on the sphere
    IsGreatest {s : ℝ | ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ s = x + 2 * y + 2 * z} 3 ∧
    -- on the sphere it is reached at (1/3, 2/3, 2/3) and nowhere else
    (∀ x y z : ℝ, (x ^ 2 + y ^ 2 + z ^ 2 = 1 ∧ x + 2 * y + 2 * z = 3) ↔
      x = 1 / 3 ∧ y = 2 / 3 ∧ z = 2 / 3) := by
  refine ⟨⟨⟨1 / 3, 2 / 3, 2 / 3, by norm_num, by norm_num⟩, ?_⟩, fun x y z => ⟨?_, ?_⟩⟩
  · rintro s ⟨x, y, z, h, rfl⟩
    nlinarith [sq_nonneg (3 * x - 1), sq_nonneg (3 * y - 2), sq_nonneg (3 * z - 2)]
  · rintro ⟨h, h3⟩
    have key : (3 * x - 1) ^ 2 + (3 * y - 2) ^ 2 + (3 * z - 2) ^ 2 = 0 := by
      linear_combination 9 * h - 6 * h3
    have hx : 3 * x - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
      linarith [sq_nonneg (3 * x - 1), sq_nonneg (3 * y - 2), sq_nonneg (3 * z - 2)]
    have hy : 3 * y - 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
      linarith [sq_nonneg (3 * x - 1), sq_nonneg (3 * y - 2), sq_nonneg (3 * z - 2)]
    have hz : 3 * z - 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 <| by
      linarith [sq_nonneg (3 * x - 1), sq_nonneg (3 * y - 2), sq_nonneg (3 * z - 2)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end Arche.Developments.AtMostThree.Claim1
