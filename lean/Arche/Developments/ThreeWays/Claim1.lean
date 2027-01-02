import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.ThreeWays.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.circle.degree.three-ways`, stated in the opening.
-/

/-- For every real `t`, `sin 2t` is `2 sin t cos t`, and it is also
`(cos t + sin t - 1)(cos t + sin t + 1)` and `(1 + cos t - sin t)(1 - cos t + sin t)`. The last two
parts are the steps `(cos t + sin t)² - 1` and `1 - (cos t - sin t)²`. -/
theorem certificate (t : ℝ) :
    Real.sin (2 * t) = 2 * Real.sin t * Real.cos t ∧
    Real.sin (2 * t) = (Real.cos t + Real.sin t - 1) * (Real.cos t + Real.sin t + 1) ∧
    Real.sin (2 * t) = (1 + Real.cos t - Real.sin t) * (1 - Real.cos t + Real.sin t) ∧
    (Real.cos t + Real.sin t - 1) * (Real.cos t + Real.sin t + 1) =
      (Real.cos t + Real.sin t) ^ 2 - 1 ∧
    (1 + Real.cos t - Real.sin t) * (1 - Real.cos t + Real.sin t) =
      1 - (Real.cos t - Real.sin t) ^ 2 := by
  have h := Real.cos_sq_add_sin_sq t
  have h2 := Real.sin_two_mul t
  refine ⟨h2, ?_, ?_, by ring, by ring⟩
  · linear_combination h2 - h
  · linear_combination h2 + h

end Arche.Developments.ThreeWays.Claim1
