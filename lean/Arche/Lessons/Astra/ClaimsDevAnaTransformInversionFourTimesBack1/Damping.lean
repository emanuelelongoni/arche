import Mathlib

open MeasureTheory Real
open scoped FourierTransform Real

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Damping

open Complex (I)
noncomputable section

def G (t : ℝ) := Complex.exp (-π * (t : ℂ)^2)
def wave (x e t : ℝ) := (𝐞 (t*x) : ℂ) * G (e*t)

set_option maxHeartbeats 600000 in
-- Generalize the Gaussian argument from Lessons.Transform.Inversion to L¹.
lemma damped (f : ℝ → ℂ) (hf : Integrable f) (x e : ℝ) (he : 0 < e) :
    (∫ t, wave x e t * 𝓕 f t) = ∫ y, G y * f (x + e*y) := by
  have expand : wave x e = fun t : ℝ =>
      Complex.exp (-π * ↑(e^2) * (t : ℂ)^2 + 2 * π * (I*x) * t) := by
    funext t
    rw [wave, G, Real.fourierChar_apply, ← Complex.exp_add]
    push_cast
    congr 1; ring
  have hi : Integrable (wave x e) := by
    rw [expand]
    simpa only [add_zero, neg_mul] using integrable_cexp_quadratic
      (b := π * ↑(e^2)) (by rw [Complex.re_ofReal_mul, Complex.ofReal_re]; exact mul_pos pi_pos (pow_pos he 2)) (2 * π * (I*x)) 0
  have transform (y : ℝ) : 𝓕 (wave x e) (x + e*y) = (e : ℂ)⁻¹ * G y := by
    have fixed : 𝓕 G = G := by
      have h := fourier_gaussian_pi (b := 1) (by simp)
      simp only [mul_one, Complex.one_cpow, div_one, one_mul] at h
      exact h
    have modulate : 𝓕 (wave x e) (x + e*y) = 𝓕 (fun t => G (e*t)) (e*y) := by
      rw [fourier_real_eq, fourier_real_eq]
      apply integral_congr_ae
      filter_upwards with t
      change 𝐞 (-(t * (x + e*y))) • (𝐞 (t*x) • G (e*t)) = _
      rw [smul_smul, ← AddChar.map_add_eq_mul, show -(t*(x + e*y))+t*x = -(t*(e*y)) by ring]
    have scale : 𝓕 (fun t => G (e*t)) (e*y) = e⁻¹ • 𝓕 G y := by
      rw [fourier_real_eq, fourier_real_eq, ← abs_of_pos (inv_pos.mpr he),
        ← Measure.integral_comp_mul_left]
      apply integral_congr_ae
      filter_upwards with t
      rw [show t*(e*y) = e*t*y by ring]
    rw [modulate, scale, fixed, Complex.real_smul, Complex.ofReal_inv]
  have exchange : (∫ t, wave x e t * 𝓕 f t) = ∫ t, 𝓕 (wave x e) t * f t := by
    change (∫ t, wave x e t • 𝓕 f t) = ∫ t, 𝓕 (wave x e) t • f t
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hi hf).symm
  rw [exchange, ← integral_add_left_eq_self _ x]
  have sub := Measure.integral_comp_mul_left
    (fun t => 𝓕 (wave x e) (x+t) * f (x+t)) e
  rw [abs_of_pos (inv_pos.mpr he), Complex.real_smul, Complex.ofReal_inv] at sub
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr he.ne'))
  rw [← sub, ← integral_const_mul]
  simp only [transform, mul_assoc]

theorem certificate (f : ℝ → ℂ) (hc : Continuous f) (hf : Integrable f)
    (ht : Integrable (𝓕 f)) (x : ℝ) :
    (∀ e : ℝ, 0 < e →
      (∫ t : ℝ, 𝓕 f t * Complex.exp (↑(2 * π * t * x) * I) *
        Complex.exp (↑(-π * e^2 * t^2))) =
      ∫ y : ℝ, f (x + e*y) * Complex.exp (↑(-π * y^2))) ∧
    f x = ∫ t : ℝ, 𝓕 f t * Complex.exp (↑(2 * π * t * x) * I) := by
  constructor
  · intro e he
    refine Eq.trans ?_ ((damped f hf x e he).trans ?_)
    · apply integral_congr_ae
      filter_upwards with t
      rw [wave, G, Real.fourierChar_apply]
      push_cast
      ring_nf
    · apply integral_congr_ae
      filter_upwards with y
      unfold G
      push_cast
      ring
  · have h := hf.fourierInv_fourier_eq ht (hc.continuousAt (x := x))
    rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul] at h
    refine h.symm.trans ?_
    apply integral_congr_ae
    filter_upwards with t
    rw [mul_neg, neg_mul, neg_mul, neg_mul, neg_neg, smul_eq_mul, mul_comm]

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Damping
