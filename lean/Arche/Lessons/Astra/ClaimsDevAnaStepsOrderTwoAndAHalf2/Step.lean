import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Step

def euler (f : ℝ → ℝ) (y h : ℝ) := y + h * f y

noncomputable def midpoint (f : ℝ → ℝ) (y h : ℝ) := y + h * f (euler f y (h/2))

theorem one_step_by_hand :
    euler id 8 (1/2) = 12 ∧ euler id 8 (1/4) = 10 ∧ midpoint id 8 (1/2) = 13 ∧
    euler (fun y => y^2) 2 1 = 6 ∧ euler (fun y => y^2) 2 (1/2) = 4 ∧
    midpoint (fun y => y^2) 2 1 = 18 := by
  norm_num [midpoint, euler]

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf2.Step
