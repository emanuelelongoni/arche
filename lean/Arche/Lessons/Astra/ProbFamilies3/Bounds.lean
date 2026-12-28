import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ProbFamilies3.Bounds

open Real

set_option maxRecDepth 4096 in
/-- Clear the denominators of the two decimal endpoints before exponentiating. -/
theorem decimal : (1.25 : ℝ) < Real.log 3.5 ∧ Real.log 3.5 < 1.26 := by
  have lower : exp 1 ^ 5 < (3.5 : ℝ) ^ 4 := by
    calc
      _ < (2.72 : ℝ) ^ 5 := by gcongr; linarith [exp_one_lt_d9]
      _ < _ := by norm_num
  have upper : (3.5 : ℝ) ^ 50 < exp 1 ^ 63 := by
    calc
      _ < (2.71 : ℝ) ^ 63 := by norm_num
      _ < _ := by gcongr; linarith [exp_one_gt_d9]
  have l := Real.log_lt_log (by positivity) lower
  have u := Real.log_lt_log (by positivity) upper
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at l
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at u
  constructor <;> norm_num at l u ⊢ <;> linarith

end Arche.Lessons.Astra.ProbFamilies3.Bounds
