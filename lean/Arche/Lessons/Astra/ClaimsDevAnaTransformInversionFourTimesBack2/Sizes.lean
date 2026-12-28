import Arche.Lessons.Transform.InversionCommuting

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Sizes

open Arche.Lessons.Transform.InversionCommuting
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap

private lemma reflect (f : S) (x : ℝ) : 𝓕 (𝓕 f) x = f (-x) := by
  have h := inversion.1 f (-x)
  rw [fourierInv_eq_fourier_neg, neg_neg] at h
  exact h.symm

private lemma fixed (f : S) : 𝓕 (f + 𝓕 f) = f + 𝓕 f ↔ Function.Even f := by
  rw [FourierTransform.fourier_add,add_comm (𝓕 f),add_left_inj]
  constructor
  · intro h x
    rw [← reflect,h]
  · intro h
    ext1 x
    exact (reflect f x).trans (h x)

theorem what_is_kept :
    (∀ f : S, (∫ x, ‖f x‖^2) = ∫ x, ‖𝓕 f x‖^2) ∧
    (∃ f : S, (∀ x, f x = (Real.exp (-(4*π)*x^2) : ℂ)) ∧
      (∀ ξ, 𝓕 f ξ = (1/2 : ℂ) * Real.exp (-(π/4)*ξ^2)) ∧
      (∫ x, ‖f x‖) = 1/2 ∧ (∫ ξ, ‖𝓕 f ξ‖) = 1 ∧
      (∫ x, ‖f x‖) ≠ ∫ ξ, ‖𝓕 f ξ‖) ∧
    (∀ (f : S) (ξ : ℝ), ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖) ∧
    (∀ f : S, Function.Even ⇑(f + 𝓕 (𝓕 f))) ∧
    (∀ f : S, 𝓕 (f + 𝓕 f) = f + 𝓕 f ↔ Function.Even f) ∧
    (∃ f : S, 𝓕 (f + 𝓕 f) ≠ f + 𝓕 f) := by
  obtain ⟨γ,hγ⟩ := bellSchwartz
  refine ⟨fun f => (SchwartzMap.integral_norm_sq_fourier f).symm,?_,
    fun f ξ => Real.norm_fourier_le_integral_norm ⇑f ξ,?_,fixed,?_⟩
  · let f : S := SchwartzMap.compCLM ℂ (g := fun x : ℝ => 2*x)
      (by fun_prop) ⟨1,1,fun x => by
        norm_num [norm_mul]
        linarith [abs_nonneg x]⟩ γ
    have hf (x : ℝ) : f x = (Real.exp (-(4*π)*x^2) : ℂ) := by
      change γ (2*x) = _
      rw [hγ,bell,Complex.ofReal_exp]
      push_cast
      ring_nf
    have ht (ξ : ℝ) : 𝓕 f ξ = (1/2 : ℂ) * Real.exp (-(π/4)*ξ^2) := by
      have eq : ⇑f = fun x : ℝ => Complex.exp (-π * 4 * x^2) := by
        funext x
        rw [hf,Complex.ofReal_exp]
        push_cast
        ring_nf
      have h4 : (4 : ℂ) ^ (1/2 : ℂ) = 2 := by
        have h := Complex.ofReal_cpow (show (0 : ℝ) ≤ 4 by norm_num) (1/2)
        rw [← Real.sqrt_eq_rpow] at h
        norm_num at h
        exact h.symm
      rw [SchwartzMap.fourier_coe,eq,fourier_gaussian_pi (b := 4) (by norm_num),
        h4,Complex.ofReal_exp]
      push_cast
      ring_nf
    have h1 : (∫ x, ‖f x‖) = 1/2 := by
      simp_rw [hf,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
      rw [integral_gaussian, show π / (4*π) = 1/4 by field_simp]
      norm_num
    have h2 : (∫ ξ, ‖𝓕 f ξ‖) = 1 := by
      simp_rw [ht,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
      rw [integral_const_mul,integral_gaussian,show π / (π/4) = 4 by field_simp]
      norm_num [norm_div]
    exact ⟨f,hf,ht,h1,h2,by rw [h1,h2]; norm_num⟩
  · intro f x
    change f (-x) + 𝓕 (𝓕 f) (-x) = f x + 𝓕 (𝓕 f) x
    rw [reflect,reflect,neg_neg,add_comm]
  · refine ⟨X γ, fun h => ?_⟩
    have eq := (fixed _).mp h 1
    rw [Xval,Xval,hγ] at eq
    simp [bell] at eq
    apply Complex.exp_ne_zero (-π)
    linear_combination -eq / 2

end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Sizes
