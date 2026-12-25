import Arche.Lessons.First.W8Digits.Finite

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.digits.euclid.what-euclid-writes-down`.

`value a₀ [a₁, …, aₙ]` is the finite continued fraction `[a₀; a₁, …, aₙ]`, a real number.
-/

open Arche.Lessons.First.W8Digits.Finite (value cf)

/-- The claim `m4`. -/
theorem certificate :
    -- the greatest common divisor 21 as a combination, with either sign
    ((462 : ℤ) * 7 - 1071 * 3 = 21 ∧ (1071 : ℤ) * 19 - 462 * 44 = 21) ∧
    -- the second name of 51/22, and the same without its last digit
    (value 2 [3, 6] = 44 / 19 ∧ value 2 [3, 6, 1] = 51 / 22) ∧
    -- the two signs
    ((51 : ℤ) * 3 - 22 * 7 = -1 ∧ (51 : ℤ) * 19 - 22 * 44 = 1) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  norm_num [value, cf]

end Arche.Developments.EuclidWritesDown.Claim4
