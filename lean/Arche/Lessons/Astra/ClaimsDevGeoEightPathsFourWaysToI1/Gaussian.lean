import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Gaussian

open MeasureTheory Complex
open scoped FourierTransform Real

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 8)

def g (t : ℝ) (x : E) : ℂ := Complex.exp (↑(-Real.pi * t * ‖x‖^2) : ℂ)

def e (z : ℂ) (x : E) : ℂ := cexp (π * I * ‖x‖^2 * z)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private def G (w : ℂ) (x : V) : ℂ := cexp (-(π * w) * ‖x‖^2)

private theorem integrable_G {w : ℂ} (hw : 0 < w.re) : Integrable (G (V := V) w) := by
  have hp : 0 < ((π:ℂ) * w).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos Real.pi_pos hw
  simpa [G] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hp 0 (0:V)

private theorem fourier_G (hdim : Module.finrank ℝ V = 8) {w : ℂ} (hw : 0 < w.re) (x : V) :
    𝓕 (G w) x = w⁻¹ ^ 4 * G w⁻¹ x := by
  have hp : 0 < ((π:ℂ) * w).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos Real.pi_pos hw
  have hn : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have wd : w ≠ 0 := fun h => by simp [h] at hw
  have dim : (Module.finrank ℝ V / 2 : ℂ) = ↑(4:ℕ) := by
    norm_num [hdim]
  unfold G
  rw [fourier_gaussian_innerProductSpace hp, dim, cpow_natCast]
  congr 1
  · rw [show (π:ℂ) / (π * w) = w⁻¹ by field_simp]
  · congr 1
    field_simp

end

private theorem g_eq (t : ℝ) : g t = G t := by
  ext1 x
  simp [g, G]

theorem integrable_g {t : ℝ} (ht : 0 < t) : Integrable (g t) := by
  rw [g_eq]
  exact integrable_G ht

theorem fourier_g {t : ℝ} (ht : 0 < t) (x : E) :
    𝓕 (g t) x = (t:ℂ)⁻¹ ^ 4 * g t⁻¹ x := by
  rw [g_eq, g_eq, ofReal_inv, fourier_G (by simp [E]) (show 0 < (t:ℂ).re from ht)]

private theorem e_eq (z : ℂ) : e z = G (-I*z) := by
  ext1 x
  unfold e G
  congr 1
  ring

theorem integrable_e {z : ℂ} (hz : 0 < z.im) : Integrable (e z) := by
  rw [e_eq]
  exact integrable_G (by simpa using hz)

theorem fourier_e {z : ℂ} (hz : 0 < z.im) (x : E) :
    𝓕 (e z) x = z⁻¹ ^ 4 * e (-1/z) x := by
  have hp : 0 < (-I*z).re := by simpa using hz
  have inv : (-I*z)⁻¹ = -I*(-1/z) := by
    rw [mul_inv, inv_neg, inv_I]
    ring
  have pow : (-I*z)⁻¹ ^ 4 = z⁻¹ ^ 4 := by
    rw [mul_inv, inv_neg, inv_I, mul_pow]
    simp
  rw [e_eq, e_eq, fourier_G (by simp [E]) hp, pow, inv]

def symmetric (t : ℝ) (x : E) : ℂ := g t x + (t:ℂ)⁻¹ ^ 4 * g t⁻¹ x

theorem fourier_symmetric {t : ℝ} (ht : 0 < t) : 𝓕 (symmetric t) = symmetric t := by
  have ht' : 0 < t⁻¹ := inv_pos.mpr ht
  have ne : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  ext1 x
  have L : 𝓕 (symmetric t) x = 𝓕 (g t) x + (t:ℂ)⁻¹ ^ 4 * 𝓕 (g t⁻¹) x := by
    simp only [Real.fourier_eq, symmetric, smul_add, ← smul_eq_mul, smul_comm _ ((t:ℂ)⁻¹ ^ 4)]
    rw [integral_add, integral_smul]
    · exact (Real.fourierIntegral_convergent_iff x).mpr (integrable_g ht)
    · exact ((Real.fourierIntegral_convergent_iff x).mpr (integrable_g ht')).smul ((t:ℂ)⁻¹ ^ 4)
  rw [L, fourier_g ht, fourier_g ht', ofReal_inv, inv_inv, inv_inv, symmetric]
  field_simp
  <;> ring

theorem m1 :
    (∀ z : ℂ, 0 < z.im → Integrable (e z) ∧ ∀ x : E, 𝓕 (e z) x = z⁻¹ ^ 4 * e (-1/z) x) ∧
    ∀ t : ℝ, 0 < t → 𝓕 (symmetric t) = symmetric t :=
  ⟨fun _ h => ⟨integrable_e h, fourier_e h⟩, fun _ h => fourier_symmetric h⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Gaussian
