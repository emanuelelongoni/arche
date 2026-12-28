import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Split
noncomputable section

open Shared MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace
variable {n : ℕ}

lemma continuousFT (g : E n → ℂ) (h : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

lemma realFT (f : E n → ℝ) (hr : Radial f) (y : E n) : (𝓕 (lift f) y).im = 0 := by
  have inv : 𝓕⁻ (lift f) = 𝓕 (lift f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    funext x
    simp [lift, hr (-x) x (norm_neg x)]
  have eq : conj (𝓕 (lift f) y) = 𝓕⁻ (lift f) y := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp [smul_eq_mul, lift, ← Complex.exp_conj, inner_neg_right]
  rw [inv] at eq
  exact Complex.conj_eq_iff_im.mp eq

lemma linear (f g : E n → ℂ) (u v : ℂ) (hf : Integrable f) (hg : Integrable g) :
    𝓕 (u • f + v • g) = u • 𝓕 f + v • 𝓕 g := by
  have h := VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (by fun_prop : Continuous fun p : E n × E n => innerₗ (E n) p.1 p.2)
    (hf.smul u) (hg.smul v)
  rw [VectorFourier.fourierIntegral_const_smul, VectorFourier.fourierIntegral_const_smul] at h
  exact h

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Split
