import Mathlib

namespace Arche.Lessons.AnalyticPrimes.ThetaIntegral
open Real Chebyshev Finset Filter Topology
noncomputable section

def error (t : ℝ) := theta (exp t) * exp (-t) - 1

/-- nt.analytic.theta-integral.proof, boundedness and the finite exponential substitution. -/
theorem substitution :
    (∀ x ≥ (1:ℝ), theta x ≤ x * log 4) ∧ Measurable error ∧
    (∀ t : ℝ, |error t| ≤ log 4 + 1) ∧
    ∀ T : ℝ, (∫ t in (0:ℝ)..T, error t) =
      ∫ x in (1:ℝ)..exp T, (theta x - x) / x^2 := by
  refine ⟨fun x hx => by rw [mul_comm]; exact theta_le_log4_mul_x (by linarith),
    ((theta_mono.measurable.comp measurable_exp).mul
      (measurable_exp.comp measurable_id.neg)).sub measurable_const, ?_, ?_⟩
  · intro t
    have hu := mul_le_mul_of_nonneg_right (theta_le_log4_mul_x (exp_pos t).le) (exp_pos (-t)).le
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hu
    unfold error
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (theta_nonneg (exp t)) (exp_pos (-t)).le,
      log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  · intro T
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := T) (g := fun x => (theta x - x) / x^2)
      continuous_exp.continuousOn (fun t _ => hasDerivAt_exp t) (fun t _ => (exp_pos t).le)
    rw [exp_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [error, Function.comp_apply, exp_neg]
    field_simp

end
end Arche.Lessons.AnalyticPrimes.ThetaIntegral
