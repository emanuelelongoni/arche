import Mathlib

open MeasureTheory Real Set
open scoped FourierTransform
open Complex (I)

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Corner

noncomputable section

private lemma splitExp (f : ℝ → ℂ) (a b : ℂ) (ha : 0 < a.re) (hb : b.re < 0)
    (hl : ∀ x : ℝ, x ≤ 0 → f x = Complex.exp (a*x))
    (hr : ∀ x : ℝ, 0 < x → f x = Complex.exp (b*x)) :
    Integrable f ∧ (∫ x, f x) = 1/a + -1/b := by
  have l : EqOn f (fun x : ℝ => Complex.exp (a*x)) (Iic 0) := fun x hx => hl x hx
  have r : EqOn f (fun x : ℝ => Complex.exp (b*x)) (Ioi 0) := fun x hx => hr x hx
  have il := (integrableOn_congr_fun l measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic ha 0)
  have ir := (integrableOn_congr_fun r measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi hb 0)
  constructor
  · simpa only [Iic_union_Ioi, integrableOn_univ] using integrableOn_union.mpr ⟨il, ir⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi il ir, setIntegral_congr_fun measurableSet_Iic l,
    setIntegral_congr_fun measurableSet_Ioi r, integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb]
  simp

def corner (x : ℝ) : ℂ := ↑(exp (-2 * π * |x|))
def profile (w : ℝ) : ℂ := ↑(1 / (π * (1 + w^2)) : ℝ)

private lemma mass (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => (exp (-a * |x|) : ℂ)) ∧
    (∫ x : ℝ, (exp (-a * |x|) : ℂ)) = 2 / a := by
  have h := splitExp (fun x : ℝ => (exp (-a * |x|) : ℂ)) a (-a) ha (by simpa)
    (by intro x hx; rw [abs_of_nonpos hx, neg_mul_neg, Complex.ofReal_exp]; push_cast; rfl)
    (by intro x hx; rw [abs_of_pos hx, Complex.ofReal_exp]; push_cast; rfl)
  exact ⟨h.1, h.2.trans (by ring)⟩

private lemma transform (w : ℝ) : 𝓕 corner w = profile w := by
  let a : ℂ := 2 * π - 2 * π * w * I
  let b : ℂ := -2 * π - 2 * π * w * I
  have ha : 0 < a.re := by simp [a]; positivity
  have hb : b.re < 0 := by simp [b]; linarith [pi_pos]
  rw [fourier_real_eq_integral_exp_smul]
  refine (splitExp _ a b ha hb ?_ ?_).2.trans ?_
  · intro x hx
    dsimp [corner, a]
    rw [abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · intro x hx
    dsimp [corner, b]
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · have na : a ≠ 0 := fun h => by simp [h] at ha
    have nb : b ≠ 0 := fun h => by simp [h] at hb
    have np : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have nw : (1 + (w : ℂ)^2) ≠ 0 := by exact_mod_cast (show 1 + w^2 ≠ 0 by positivity)
    unfold profile
    push_cast
    field_simp
    unfold a b
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma ic : Integrable corner := by
  unfold corner
  simpa only [neg_mul] using (mass (2 * π) (by positivity)).1

private lemma ip : Integrable profile := by
  have h : Integrable (fun w : ℝ => ((π⁻¹ * (1 + w^2)⁻¹ : ℝ) : ℂ)) :=
    (integrable_inv_one_add_sq.const_mul π⁻¹).ofReal
  unfold profile
  simpa only [one_div, mul_inv] using h

private lemma inverse (x : ℝ) : 𝓕 profile x = corner x := by
  have h := ic.fourierInv_fourier_eq (by rw [show 𝓕 corner = profile from funext transform]; exact ip)
    ((show Continuous corner by unfold corner; fun_prop).continuousAt (x := -x))
  rw [fourierInv_eq_fourier_neg, neg_neg, show 𝓕 corner = profile from funext transform] at h
  simpa only [corner, abs_neg] using h

private lemma cosine (x : ℝ) :
    (∫ w : ℝ, cos (2 * π * w * x) / (1 + w^2)) = π * exp (-2 * π * |x|) := by
  let g (w : ℝ) := Complex.exp (↑(-2 * π * w * x) * I) * profile w
  have hi : Integrable g := by
    refine ip.norm.mono' (by unfold g profile; fun_prop) ?_
    filter_upwards with w
    simp [g, Complex.norm_exp]
  have hg : (∫ w, g w) = corner x := by
    rw [← inverse, fourier_real_eq_integral_exp_smul]
    rfl
  change _ = π * (corner x).re
  rw [← hg, ← RCLike.re_to_complex, ← integral_re hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  change _ = π * (g w).re
  unfold g profile
  rw [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
    neg_mul, neg_mul, neg_mul, cos_neg, mul_zero, sub_zero]
  field_simp [Real.pi_ne_zero]

private lemma square : (∫ w : ℝ, 1 / (1 + w^2)^2) = π / 2 := by
  have swap : (∫ w, profile w * profile w) = ∫ x, corner x * corner x := by
    conv_lhs => arg 2; ext w; lhs; rw [← transform]
    conv_rhs => arg 2; ext x; rhs; rw [← inverse]
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner ic ip)
  have hc : (∫ x, corner x * corner x) = 2 / ((4 : ℂ) * π) := by
    have h := (mass (4 * π) (by positivity)).2
    push_cast only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
    rw [← h]
    apply integral_congr_ae
    filter_upwards with x
    unfold corner
    rw [← Complex.ofReal_mul, ← exp_add]
    congr 2
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = (π : ℂ)^2 * (∫ w, profile w * profile w) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with w
      unfold profile
      push_cast
      have np : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    _ = _ := by
      rw [swap, hc]
      push_cast
      have np : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      norm_num

theorem certificate :
    (∀ w : ℝ, 𝓕 (fun x : ℝ => (exp (-2 * π * |x|) : ℂ)) w =
      ↑(1 / (π * (1 + w^2)) : ℝ)) ∧
    (∀ x : ℝ, (∫ w : ℝ, cos (2 * π * w * x) / (1 + w^2)) = π * exp (-2 * π * |x|)) ∧
    (∫ w : ℝ, 1 / (1 + w^2)^2) = π / 2 :=
  ⟨transform, cosine, square⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack1.Corner
