import Arche.Lessons.FourierPointwise.Shared

open MeasureTheory Arche.Lessons.FourierPointwise.Shared
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Three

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

private lemma endpoint (n : ℤ) : wave n 1 = 1 := by simpa using wave_per n 0

private lemma half (n : ℤ) : wave (-n) (1/2) = if Even n then 1 else -1 := by
  unfold wave
  rw [show 2 * (π : ℂ) * Complex.I * ↑(-n) * ((1/2 : ℝ) : ℂ) =
    ((-n : ℤ) : ℂ) * (π * Complex.I) by push_cast; ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  simp

lemma first {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..1, (x : ℂ) * wave (-n) x) = 1 / rate (-n) := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := x)
  rw [parts (neg_ne_zero.mpr hn) 0 1 (v := fun _ => 1) d continuous_const]
  simp [endpoint, wave_mean, hn]

lemma second {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..1, (x : ℂ) * (1 - x) * wave (-n) x) = 2 / rate (-n)^2 := by
  have d (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) * (1 - t)) (1 - 2*x : ℂ) x := by
    have h := Complex.ofRealCLM.hasDerivAt (x := x)
    convert! h.mul (h.const_sub 1) using 1
    simp
    ring
  rw [parts (neg_ne_zero.mpr hn) 0 1 (v := fun x => 1 - 2*x) d (by fun_prop)]
  have c : Continuous (fun x : ℝ => 2 * ((x : ℂ) * wave (-n) x)) := by fun_prop
  simp_rw [sub_mul, one_mul, mul_assoc]
  rw [intervalIntegral.integral_sub ((wave_cont _).intervalIntegrable _ _)
      (c.intervalIntegrable _ _), intervalIntegral.integral_const_mul, first hn, wave_mean]
  simp [hn]
  ring

lemma third {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..1, (↑|x - 1/2| : ℂ) * wave (-n) x) =
      2 * (wave (-n) (1/2) - 1) / rate (-n)^2 := by
  have c : Continuous (fun x : ℝ => (↑|x - 1/2| : ℂ) * wave (-n) x) := by fun_prop
  have l : (∫ x in (0:ℝ)..1/2, (↑|x - 1/2| : ℂ) * wave (-n) x) =
      ∫ x in (0:ℝ)..1/2, (1/2 - x : ℂ) * wave (-n) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    push_cast
    rfl
  have r : (∫ x in (1/2:ℝ)..1, (↑|x - 1/2| : ℂ) * wave (-n) x) =
      ∫ x in (1/2:ℝ)..1, ((x : ℂ) - 1/2) * wave (-n) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    push_cast
    rfl
  have dl (x : ℝ) : HasDerivAt (fun t : ℝ => (1/2 - t : ℂ)) (-1) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (1/2 : ℂ)
  have dr (x : ℝ) : HasDerivAt (fun t : ℝ => ((t : ℂ) - 1/2)) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (1/2 : ℂ)
  have h := neg_ne_zero.mpr hn
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (1/2))
      (c.intervalIntegrable (1/2) 1), l, r,
    parts h 0 (1/2) (v := fun _ => -1) dl continuous_const,
    parts h (1/2) 1 (v := fun _ => 1) dr continuous_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    wave_integral h, wave_integral h, endpoint, wave_at]
  push_cast
  ring

theorem three (n : ℤ) (hn : n ≠ 0) :
    coeff (fun x => (x : ℂ)) n = -1 / (2 * π * Complex.I * n) ∧
    coeff (fun x => (x : ℂ) * (1-x)) n = -1 / (2 * (π : ℂ)^2 * n^2) ∧
    coeff (fun x => (↑|x - 1/2| : ℂ)) n = if Even n then 0 else 1 / ((π : ℂ)^2 * n^2) := by
  unfold coeff
  rw [first hn, second hn, third hn, half]
  have e : rate (-n)^2 = -4 * (π : ℂ)^2 * n^2 := by
    unfold rate
    push_cast
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [e]
  have pn : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have nn : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold rate
  push_cast
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Three
