import Arche.Developments.EuclidWritesDown.Common
import Arche.Lessons.First.W8Digits.Finite

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.digits.euclid.what-euclid-writes-down`.

`value a₀ [a₁, …, aₙ]` is the finite continued fraction `[a₀; a₁, …, aₙ]`, a real number.
-/

open Arche.Lessons.First.W8Digits.Finite (value cf)

/-- The claim `m1`. -/
theorem certificate :
    -- the quotients for 297 and 210, and the last divisor
    (quotients 297 210 = [1, 2, 2, 2, 2, 2] ∧ lastDivisor 297 210 = 3) ∧
    -- the quotients for 1071 and 462 and for 51 and 22
    (quotients 1071 462 = [2, 3, 7] ∧ quotients 51 22 = [2, 3, 7]) ∧
    -- the quotients for 210 and 148
    quotients 210 148 = [1, 2, 2, 1, 1, 2, 2] ∧
    -- the values of the continued fractions
    ((297 / 210 : ℝ) = 99 / 70 ∧ (99 / 70 : ℝ) = value 1 [2, 2, 2, 2, 2]) ∧
    ((1071 / 462 : ℝ) = 51 / 22 ∧ (51 / 22 : ℝ) = value 2 [3, 7]) ∧
    (210 / 148 : ℝ) = value 1 [2, 2, 1, 1, 2, 2] ∧
    -- half of a sheet with the ratio √2 has the ratio √2
    (∀ a b : ℝ, 0 < b → b < a → a / b = √2 → b / (a / 2) = √2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a b hb hab h => ?_⟩
  · norm_num [quotients_pos, quotients_zero, lastDivisor_pos, lastDivisor_zero]
  · norm_num [quotients_pos, quotients_zero]
  · norm_num [quotients_pos, quotients_zero]
  · norm_num [value, cf]
  · norm_num [value, cf]
  · norm_num [value, cf]
  · have ha : 0 < a := hb.trans hab
    have e : a = √2 * b := (div_eq_iff hb.ne').mp h
    have s : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_eq_iff (by positivity), e]
    linear_combination (-b / 2) * s

end Arche.Developments.EuclidWritesDown.Claim1
