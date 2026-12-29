import Mathlib
import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Tent

open MeasureTheory Real Set
open scoped FourierTransform Convolution

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Tents

noncomputable section

open Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1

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

def tent (x : ℝ) : ℂ := ↑(max (1 - |x|) 0)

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

theorem tent_transform (y : ℝ) :
    𝓕 tent y = (sinc (π*y) : ℂ)^2 := by
  have hb : Integrable box := integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
  rw [← tentConv, Real.fourier_mul_convolution_eq hb hb, boxFT, sq]

theorem dilation (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun x => f (a*x)) y = (a⁻¹ : ℝ) • 𝓕 f (y/a) := by
  simp only [Real.fourier_real_eq_integral_exp_smul]
  let g (x : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * (y/a)) * Complex.I) • f x
  have eq (x : ℝ) : -2 * π * (a*x) * (y/a) = -2 * π * x * y := by
    field_simp [ha.ne']
  change (∫ x, Complex.exp (↑(-2 * π * x * y) * Complex.I) • f (a*x)) =
    a⁻¹ • ∫ x, g x
  have hg (x : ℝ) : Complex.exp (↑(-2 * π * x * y) * Complex.I) • f (a*x) = g (a*x) := by
    unfold g
    rw [eq]
  simp_rw [hg]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha)]

def scaledTent (x : ℝ) : ℂ := 4 * tent x

private theorem scale_transform (y : ℝ) :
    𝓕 scaledTent y = 4 * (sinc (π*y) : ℂ)^2 := by
  change 𝓕 ((4 : ℂ) • tent) y = _
  have h := congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (innerₗ ℝ) tent (4 : ℂ)) y
  change 𝓕 ((4 : ℂ) • tent) y = (4 : ℂ)*𝓕 tent y at h
  exact h.trans (congrArg (fun z : ℂ => 4*z) (tent_transform y))

set_option maxHeartbeats 600000 in
theorem two_ends :
    scaledTent 0 = 4 ∧
    HasSum (fun k : ℤ => scaledTent (2*k)) 4 ∧
    𝓕 scaledTent 0 / 2 = 2 ∧
    HasSum (fun k : ℤ => 𝓕 scaledTent ((k : ℝ)/2) / 2) 4 ∧
    (∑' k : {k : ℤ // k ∉ ({0} : Finset ℤ)}, 𝓕 scaledTent ((k.val : ℝ)/2)/2) = 2 := by
  have physical (x : ℝ) : tent x = (Tent.f x : ℂ) := by simp [tent, Tent.f, max_comm]
  have frequency (x : ℝ) : sinc (π*x) = Tent.s x := by
    by_cases h : x = 0
    · simp [h, Tent.s]
    · simp [Tent.s, h, sinc_of_ne_zero (mul_ne_zero pi_ne_zero h)]
  obtain ⟨hp,hf,_⟩ := Tent.m1.1 2 (by norm_num)
  have hp' : HasSum (fun k : ℤ => (Tent.f (k*2) : ℂ)) 1 := Complex.hasSum_ofReal.mpr hp
  have hf' : HasSum (fun k : ℤ => ((Tent.s (k/2)^2 : ℝ) : ℂ)) 2 := Complex.hasSum_ofReal.mpr hf
  have ih : HasSum (fun k : ℤ => scaledTent (2*k)) 4 := by
    have e := hp'.mul_left (4 : ℂ)
    simpa [scaledTent, physical, mul_comm (2 : ℝ)] using e
  have it : HasSum (fun k : ℤ => 𝓕 scaledTent ((k : ℝ)/2)/2) 4 := by
    have e := (hf'.mul_left (4 : ℂ)).div_const (2 : ℂ)
    simpa [scale_transform, frequency] using e
  refine ⟨by norm_num [scaledTent,tent], ih, by norm_num [scale_transform], it, ?_⟩
  have hh := it.summable.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  rw [Finset.sum_singleton, it.tsum_eq] at hh
  have hz : 𝓕 scaledTent (((0 : ℤ) : ℝ)/2)/2 = 2 := by norm_num [scale_transform]
  rw [hz] at hh
  linear_combination hh

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Tents
