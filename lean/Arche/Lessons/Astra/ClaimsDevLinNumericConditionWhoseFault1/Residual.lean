import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.Residual

theorem certificate :
    (∀ x y : ℝ, (0.780*x + 0.563*y = 0.217 ∧ 0.913*x + 0.659*y = 0.254) ↔
      x = 1 ∧ y = -1) ∧
    (0.217:ℝ) - (0.780*0.999 + 0.563*(-1.001)) = 0.001343 ∧
    (0.254:ℝ) - (0.913*0.999 + 0.659*(-1.001)) = 0.001572 ∧
    (0.217:ℝ) - (0.780*0.341 + 0.563*(-0.087)) = 0.000001 ∧
    (0.254:ℝ) - (0.913*0.341 + 0.659*(-0.087)) = 0 ∧
    (0.780:ℝ)*0.659 - 0.563*0.913 = 0.000001 ∧
    (∀ x y : ℝ, (0.780*x + 0.563*y = 0.216999 ∧ 0.913*x + 0.659*y = 0.254) ↔
      x = 0.341 ∧ y = -0.087) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  all_goals
    intro x y
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith

end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.Residual
