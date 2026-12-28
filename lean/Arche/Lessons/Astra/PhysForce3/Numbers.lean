import Mathlib

namespace Arche.Lessons.Astra.PhysForce3.Numbers
open Real

/-- The SI radius is 6371 km times 1000. The five errors are below half a
unit in the last place displayed in the argument or answer. -/
theorem estimates :
    let R : ℝ := 6371 * 1000
    let g : ℝ := 9.81
    |√(R/g) - 806| < 1/2 ∧
    |π * √(R/g) - 2532| < 1/2 ∧
    |π * √(R/g) / 60 - 42| < 1/2 ∧
    |√(g*R) - 7906| < 1/2 ∧
    |√(g*R) / 1000 - 7.9| < 0.05 := by
  intro R g
  have lo : 805.877 < √(R/g) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [R,g]
  have hi : √(R/g) < 805.879 := by
    rw [Real.sqrt_lt (by norm_num [R,g]) (by norm_num)]
    norm_num [R,g]
  have vlo : 7905.66 < √(g*R) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [R,g]
  have vhi : √(g*R) < 7905.67 := by
    rw [Real.sqrt_lt (by norm_num [R,g]) (by norm_num)]
    norm_num [R,g]
  have tlo := mul_lt_mul_of_pos_left lo pi_pos
  have thi := mul_lt_mul_of_pos_left hi pi_pos
  simp only [abs_lt]
  constructor
  · constructor <;> linarith
  constructor
  · constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  constructor
  · constructor <;> linarith [pi_gt_d20, pi_lt_d20]
  constructor <;> constructor <;> linarith

end Arche.Lessons.Astra.PhysForce3.Numbers
