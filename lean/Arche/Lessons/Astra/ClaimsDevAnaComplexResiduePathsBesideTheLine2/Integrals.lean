import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Integrals
open MeasureTheory Real
open scoped FourierTransform

private lemma scaled (a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, 1 / (x^2 + a^2)) = π/a := by
  calc
    _ = ∫ x : ℝ, (1 / a^2) * (1 + (a⁻¹ * x)^2)⁻¹ := by
      congr 1
      ext x
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr ha)]
      field_simp

theorem two_areas :
    (∫ x : ℝ, 1 / (x^2 + 2*x + 5)) = π/2 ∧
    (∫ x : ℝ, 1 / ((x^2 + 1)*(x^2 + 4))) = π/6 := by
  have h2 : (∫ x : ℝ, 1 / (x^2 + 4)) = π/2 := by simpa [show (2:ℝ)^2 = 4 by norm_num] using scaled 2 (by norm_num)
  have h1 : (∫ x : ℝ, 1 / (x^2 + 1)) = π := by simpa using scaled 1 (by norm_num)
  constructor
  · calc
      _ = ∫ x : ℝ, 1 / ((x+1)^2 + 4) := by congr 1; ext; ring_nf
      _ = _ := by rw [integral_add_right_eq_self (fun x : ℝ => 1 / (x^2 + 4)) 1, h2]
  · have i1 := Integrable.of_integral_ne_zero (h1.trans_ne pi_pos.ne')
    have i2 := Integrable.of_integral_ne_zero (h2.trans_ne (by positivity))
    calc
      _ = ∫ x : ℝ, (1 / (x^2 + 1) - 1 / (x^2 + 4)) / 3 := by
        congr 1
        ext x
        field_simp
        ring
      _ = _ := by rw [integral_div, integral_sub i1 i2, h1, h2]; ring

private theorem rough :
    |∫ x : ℝ, cos (5*x) / (1 + x^2)| ≤ π ∧
    (∫ x : ℝ, cos (5*x) / (1 + x^2)) ≠ 3.5 := by
  suffices h : |∫ x : ℝ, cos (5*x) / (1 + x^2)| ≤ π from
    ⟨h, ne_of_lt ((le_abs_self _).trans_lt (h.trans_lt (by linarith [pi_lt_d2])))⟩
  rw [← Real.norm_eq_abs, ← integral_univ_inv_one_add_sq]
  apply norm_integral_le_of_norm_le integrable_inv_one_add_sq
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + x^2), ← one_div]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)

open Complex (I)
noncomputable section

private def decay (x : ℝ) : ℂ := Real.exp (-6 * π * |x|)

private lemma transform_decay (w : ℝ) :
    𝓕 decay w = (((3/π) * (1/(w^2 + 9)) : ℝ) : ℂ) := by
  let a : ℂ := 6*π - 2*π*w*I
  let b : ℂ := -6*π - 2*π*w*I
  have ha : 0 < a.re := by simp [a]; positivity
  have hb : b.re < 0 := by simp [b]; linarith [pi_pos]
  let g := fun x : ℝ => Complex.exp (↑(-2 * π * x * w) * I) * decay x
  have left : Set.EqOn g (fun x => Complex.exp (a * x)) (Set.Iic 0) := by
    intro x hx
    simp only [g, decay, abs_of_nonpos (Set.mem_Iic.mp hx), Complex.ofReal_exp,
      ← Complex.exp_add, a]
    congr 1
    push_cast
    ring
  have right : Set.EqOn g (fun x => Complex.exp (b * x)) (Set.Ioi 0) := by
    intro x hx
    simp only [g, decay, abs_of_pos (Set.mem_Ioi.mp hx), Complex.ofReal_exp,
      ← Complex.exp_add, b]
    congr 1
    push_cast
    ring
  have hl : IntegrableOn g (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic ha 0).congr_fun left.symm measurableSet_Iic
  have hr : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun right.symm measurableSet_Ioi
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, g x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hl hr, setIntegral_congr_fun measurableSet_Iic left,
    setIntegral_congr_fun measurableSet_Ioi right, integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hw : (w:ℂ)^2 + 9 ≠ 0 := by exact_mod_cast (show w^2 + 9 ≠ 0 by positivity)
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  push_cast
  field_simp
  unfold a b
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem waves (t : ℝ) (htp : 0 < t) :
    (∫ x : ℝ, cos (2*π*x*t) / (x^2 + 9)) = π/3 * Real.exp (-6*π*t) := by
  have hf : Integrable decay := by
    have h := transform_decay 0
    rw [Real.fourier_real_eq_integral_exp_smul] at h
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h
    apply Integrable.of_integral_ne_zero
    rw [h]
    exact_mod_cast (by positivity : (3/π) * (1/((0:ℝ)^2 + 9)) ≠ 0)
  have h9 : Integrable (fun x : ℝ => 1 / (x^2 + 9)) := by
    apply Integrable.of_integral_ne_zero
    rw [show (9:ℝ) = 3^2 by norm_num, scaled 3 (by norm_num)]
    positivity
  have ht : Integrable (𝓕 decay) := by
    rw [funext transform_decay]
    exact (h9.const_mul (3/π)).ofReal
  have hc : Continuous decay := by unfold decay; fun_prop
  have h := hf.fourierInv_fourier_eq ht (hc.continuousAt (x := t))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  let G := fun x : ℝ => Complex.exp (↑(-2 * π * x * -t) * I) * 𝓕 decay x
  have hg : Integrable G := by
    apply Integrable.of_integral_ne_zero
    change (∫ x, G x) = _ at h
    rw [h]
    unfold decay
    exact_mod_cast (Real.exp_pos _).ne'
  have eq : (∫ x, (3/π) * (cos (2*π*x*t) / (x^2 + 9))) = Real.exp (-6*π*t) := by
    calc
      _ = ∫ x, (G x).re := by
        congr 1
        ext x
        rw [show G x = Complex.exp (↑(2*π*x*t) * I) * 𝓕 decay x by
          unfold G; rw [show -2 * π * x * -t = 2*π*x*t by ring], transform_decay,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
        ring
      _ = (∫ x, G x).re := integral_re hg
      _ = _ := by
        change (∫ x, G x) = _ at h
        rw [h, decay, Complex.ofReal_re, abs_of_pos htp]
  rw [integral_const_mul] at eq
  calc
    _ = (π/3) * ((3/π) * ∫ x : ℝ, cos (2*π*x*t) / (x^2 + 9)) := by
      rw [← mul_assoc, show (π/3)*(3/π) = 1 by have := pi_pos.ne'; field_simp, one_mul]
    _ = _ := by rw [eq]

theorem waves_and_poles :
    (∫ x : ℝ, cos (2*x) / (x^2 + 9)) = π/3 * Real.exp (-6) := by
  have h := waves (1/π) (by positivity)
  have := pi_pos.ne'
  simpa only [show -6*π*(1/π) = -6 by field_simp,
    show ∀ x : ℝ, 2*π*x*(1/π) = 2*x by intro x; field_simp] using h

theorem too_large :
    |∫ x : ℝ, cos (5*x) / (1 + x^2)| ≤ π ∧
    (∫ x : ℝ, cos (5*x) / (1 + x^2)) ≠ 3.5 ∧
    (∫ x : ℝ, cos (5*x) / (1 + x^2)) = π * Real.exp (-5) := by
  refine ⟨rough.1, rough.2, ?_⟩
  let f := fun x : ℝ => cos (2*π*x*(5/(6*π))) / (x^2 + 9)
  have h : (∫ x, f x) = π/3 * Real.exp (-5) := by
    have := pi_pos.ne'
    simpa only [show -6*π*(5/(6*π)) = -5 by field_simp] using waves (5/(6*π)) (by positivity)
  calc
    _ = ∫ x : ℝ, 9 * f (3*x) := by
      congr 1
      ext x
      have := pi_pos.ne'
      unfold f
      rw [show 2*π*(3*x)*(5/(6*π)) = 5*x by field_simp; ring]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_mul_left f 3, h]
      norm_num
      ring

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Integrals
