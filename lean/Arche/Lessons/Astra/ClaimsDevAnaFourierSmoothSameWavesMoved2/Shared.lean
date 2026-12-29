import Arche.Lessons.FourierPointwise.Shared

open MeasureTheory Arche.Lessons.FourierPointwise.Shared
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Shared

def rate (n : ℤ) : ℂ := 2 * π * Complex.I * n

lemma rate_ne {n : ℤ} (hn : n ≠ 0) : rate n ≠ 0 := by
  simp [rate, Real.pi_ne_zero, hn]

lemma wave_integral {n : ℤ} (hn : n ≠ 0) (a b : ℝ) :
    (∫ x in a..b, wave n x) = (wave n b - wave n a) / rate n :=
  integral_exp_mul_complex (rate_ne hn)

lemma parts {n : ℤ} (hn : n ≠ 0) (a b : ℝ) {u v : ℝ → ℂ}
    (du : ∀ x, HasDerivAt u (v x) x) (cv : Continuous v) :
    (∫ x in a..b, u x * wave n x) =
    (u b * wave n b - u a * wave n a - (∫ x in a..b, v x * wave n x)) / rate n := by
  have dw (x : ℝ) : HasDerivAt (fun t => wave n t / rate n) (wave n x) x := by
    have d := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (rate n)).cexp).div_const (rate n)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at d
    rw [mul_div_cancel_right₀ _ (rate_ne hn)] at d
    exact d
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => du x) (fun x _ => dw x)
    (cv.intervalIntegrable _ _) ((wave_cont n).intervalIntegrable _ _)]
  simp_rw [← mul_div_assoc, intervalIntegral.integral_div, sub_div]

lemma endpoint (n : ℤ) : wave n 1 = 1 := by simpa using wave_per n 0

lemma half (n : ℤ) : wave (-n) (1/2) = if Even n then 1 else -1 := by
  unfold wave
  rw [show 2 * (π : ℂ) * Complex.I * ↑(-n) * ((1/2 : ℝ) : ℂ) =
    ((-n : ℤ) : ℂ) * (π * Complex.I) by push_cast; ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  simp

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Shared
