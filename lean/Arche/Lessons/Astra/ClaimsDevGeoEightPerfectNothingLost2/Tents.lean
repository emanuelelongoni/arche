import Arche.Lessons.Transform.Sinc
import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Tent

open MeasureTheory Real Set
open scoped FourierTransform Convolution

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Tents

noncomputable section

open Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1

def unitTent (x : ℝ) : ℂ := ↑(max (1 - |x|) 0)

open private box boxFT tent tentConv from Arche.Lessons.Transform.Sinc in
theorem tent_transform (y : ℝ) :
    𝓕 unitTent y = (sinc (π*y) : ℂ)^2 := by
  change 𝓕 tent y = _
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

def scaledTent (x : ℝ) : ℂ := 4 * unitTent x

private theorem scale_transform (y : ℝ) :
    𝓕 scaledTent y = 4 * (sinc (π*y) : ℂ)^2 := by
  change 𝓕 ((4 : ℂ) • unitTent) y = _
  have h := congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (innerₗ ℝ) unitTent (4 : ℂ)) y
  change 𝓕 ((4 : ℂ) • unitTent) y = (4 : ℂ)*𝓕 unitTent y at h
  exact h.trans (congrArg (fun z : ℂ => 4*z) (tent_transform y))

set_option maxHeartbeats 600000 in
theorem two_ends :
    scaledTent 0 = 4 ∧
    HasSum (fun k : ℤ => scaledTent (2*k)) 4 ∧
    𝓕 scaledTent 0 / 2 = 2 ∧
    HasSum (fun k : ℤ => 𝓕 scaledTent ((k : ℝ)/2) / 2) 4 ∧
    (∑' k : {k : ℤ // k ∉ ({0} : Finset ℤ)}, 𝓕 scaledTent ((k.val : ℝ)/2)/2) = 2 := by
  have physical (x : ℝ) : unitTent x = (Tent.f x : ℂ) := by simp [unitTent, Tent.f, max_comm]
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
  refine ⟨by norm_num [scaledTent,unitTent], ih, by norm_num [scale_transform], it, ?_⟩
  have hh := it.summable.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  rw [Finset.sum_singleton, it.tsum_eq] at hh
  have hz : 𝓕 scaledTent (((0 : ℤ) : ℝ)/2)/2 = 2 := by norm_num [scale_transform]
  rw [hz] at hh
  linear_combination hh

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Tents
