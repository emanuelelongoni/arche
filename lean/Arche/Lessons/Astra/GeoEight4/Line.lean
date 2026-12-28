import Mathlib

open MeasureTheory FourierTransform Real Filter Set Topology
open scoped FourierTransform SchwartzMap NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.GeoEight4.Line
open scoped Convolution
-- Adapt the private interval and convolution calculations in Arche.Lessons.Transform.Sinc.
private def box : ℝ → ℂ := (Icc (-1/2 : ℝ) (1/2)).indicator fun _ => 1
private lemma boxFT (x : ℝ) : 𝓕 box x = (sinc (π*x) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let c := -2 * ((π*x : ℝ) : ℂ) * Complex.I
  have h : (fun v : ℝ => Complex.exp (↑(-2 * π * v * x) * Complex.I) • box v) =
      (Icc (-1/2 : ℝ) (1/2)).indicator (fun v => Complex.exp (c*v)) := by
    funext v
    simp only [box, indicator, smul_eq_mul]
    split
    · rw [mul_one]
      unfold c
      push_cast
      ring_nf
    · simp
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)]
  by_cases hx : x = 0
  · subst x
    norm_num [c, intervalIntegral.integral_const]
  have hp := mul_ne_zero pi_ne_zero hx
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr hp)) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, sinc_of_ne_zero hp, Complex.ofReal_div (sin _) _,
    Complex.ofReal_sin, Complex.sin, div_eq_iff hc]
  have hy := Complex.ofReal_ne_zero.mpr hp
  unfold c
  generalize (↑(π*x) : ℂ) = y at hy ⊢
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

private def tent (x : ℝ) : ℂ := ↑(max (1 - |x|) 0)

private lemma tentConv : convolution box box (ContinuousLinearMap.mul ℂ ℂ) volume = tent := by
  funext x
  let J := Icc (max (-1/2) (x-1/2)) (min (1/2) (x+1/2))
  have h : (fun y => box y * box (x-y)) = J.indicator (fun _ => (1 : ℂ)) := by
    funext y
    simp only [box, J, indicator, mem_Icc, max_le_iff, le_min_iff]
    split_ifs <;> simp <;> grind
  change (∫ y, box y * box (x-y)) = _
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc,
    Complex.real_smul, mul_one]
  unfold tent
  congr 2
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx, min_eq_right (by linarith), max_eq_left (by linarith : x-1/2 ≤ -1/2)]
    ring_nf
  · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith : -1/2 ≤ x-1/2)]
    ring_nf

def f (x : ℝ) := max 0 (1 - |x|)
def hat (x : ℝ) := sinc (π*x)^2

private lemma decay (x : ℝ) : |hat x| ≤ 4 / (1+|x|)^2 := by
  rw [hat, abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity), ← mul_pow]
  have h : |sinc (π*x)| * (1+|x|) ≤ 2 := by
    rcases le_or_gt |x| 1 with h|h
    · nlinarith [abs_sinc_le_one (π*x), abs_nonneg (sinc (π*x))]
    have hx : π*x ≠ 0 := mul_ne_zero pi_ne_zero (abs_pos.mp (by linarith))
    rw [sinc_of_ne_zero hx, abs_div, abs_mul, abs_of_pos pi_pos,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_sin_le_one (π*x), pi_gt_three]
  nlinarith [sq_le_sq.mpr (show |sinc (π*x)*(1+|x|)| ≤ |(2:ℝ)| by
    rw [abs_mul, abs_of_pos (show 0 < 1+|x| by positivity), abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact h)]

theorem certificate :
    Continuous f ∧ f 0 = 1 ∧ hat 0 = 1 ∧
    (∀ x : ℝ, 𝓕 (fun t => (f t : ℂ)) x = (hat x : ℂ)) ∧
    (∀ x ≠ 0, hat x = (sin (π*x)/(π*x))^2) ∧
    (∀ x : ℝ, (1 ≤ |x| → f x = 0) ∧ 0 ≤ hat x ∧
      |f x| ≤ 4 / (1+|x|)^2 ∧ |hat x| ≤ 4 / (1+|x|)^2) ∧
    2 * (1/2 : ℝ)^1 * f 0 / hat 0 = 1 ∧
    (∀ x : ℝ, hat x = 0 ↔ x ≠ 0 ∧ ∃ n : ℤ, x = n) := by
  have f0 : f 0 = 1 := by norm_num [f]
  have h0 : hat 0 = 1 := by simp [hat]
  refine ⟨by unfold f; fun_prop, f0, h0, ?_, ?_, ?_, by norm_num [f0,h0], ?_⟩
  · intro x
    have hb : MemLp box 1 := memLp_indicator_const 1
      measurableSet_Icc.nullMeasurableSet _ (Or.inr measure_Icc_lt_top.ne)
    have hi := memLp_one_iff_integrable.mp hb
    have eq : (fun t => (f t : ℂ)) = tent := by funext t; simp [tent, f, max_comm]
    rw [eq, ← tentConv, Real.fourier_mul_convolution_eq hi hi, boxFT, hat, Complex.ofReal_pow, sq]
  · intro x hx
    rw [hat, sinc_of_ne_zero (mul_ne_zero pi_ne_zero hx)]
  · intro x
    have out (h : 1 ≤ |x|) : f x = 0 := max_eq_left (by linarith)
    refine ⟨out, sq_nonneg _, ?_, decay x⟩
    rcases le_total 1 |x| with h|h
    · rw [out h, abs_zero]; positivity
    rw [f, max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg x, mul_nonneg (abs_nonneg x) (sq_nonneg (1+|x|))]
  · intro x
    by_cases hx : x = 0
    · simp [hx, h0]
    rw [hat, sinc_of_ne_zero (mul_ne_zero pi_ne_zero hx), sq_eq_zero_iff,
      div_eq_zero_iff, or_iff_left (mul_ne_zero pi_ne_zero hx), sin_eq_zero_iff,
      and_iff_right hx]
    exact exists_congr fun n => by rw [mul_comm π x, mul_left_inj' pi_ne_zero, eq_comm]

end Arche.Lessons.Astra.GeoEight4.Line
