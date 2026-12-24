import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

namespace Arche.Lessons.SecondProofs.GaussianBeta

open Real MeasureTheory Set Filter Topology intervalIntegral

/-- The integrand of the Beta integral with both arguments one half. -/
noncomputable def g (t : ℝ) : ℝ := (√(t * (1 - t)))⁻¹

lemma complexForm {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (t:ℂ) ^ ((1/2:ℂ) - 1) * (1 - (t:ℂ)) ^ ((1/2:ℂ) - 1) = (g t : ℂ) := by
  have h1 : (0:ℝ) < 1 - t := by linarith [ht.2]
  have e : ((1/2:ℂ) - 1) = ((-(1/2) : ℝ) : ℂ) := by push_cast; norm_num
  have e2 : (1 - (t:ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [e, e2, ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow h1.le, ← Complex.ofReal_mul]
  congr 1
  rw [rpow_neg ht.1.le, rpow_neg h1.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow, g, sqrt_mul ht.1.le,
    mul_inv]

/-- The Beta integral converges. -/
lemma integrable : IntegrableOn g (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := 1/2) (v := 1/2) (by norm_num) (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  have h2 : IntegrableOn (fun t => (g t : ℂ)) (Ioo 0 1) :=
    h.congr_fun (fun t ht => complexForm ht) measurableSet_Ioo
  simpa using h2.re

/-- Step 1, the citation: the square of `Γ(1/2)` is a Beta integral. -/
lemma square : Gamma (1/2) ^ 2 = ∫ t in (0:ℝ)..1, g t := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1/2) (t := 1/2)
    (by norm_num) (by norm_num)
  have e : Complex.betaIntegral (1/2) (1/2) = ((∫ t in (0:ℝ)..1, g t : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal,
      integral_of_le zero_le_one, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => complexForm ht)
  have half : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, show (1/2 + 1/2 : ℂ) = 1 by norm_num, Complex.Gamma_one, one_mul, half,
    Complex.Gamma_ofReal] at h
  rw [sq]
  exact_mod_cast h

lemma substituted {φ : ℝ} (h : φ ∈ Ioo 0 (π/2)) : g (sin φ ^ 2) * (2 * sin φ * cos φ) = 2 := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩
  have e : sin φ ^ 2 * (1 - sin φ ^ 2) = (sin φ * cos φ) ^ 2 := by
    rw [← cos_sq']; ring
  rw [g, e, sqrt_sq (by positivity)]
  field_simp

/-- Step 1. Substitute the square of the sine. -/
lemma step1 : Gamma (1/2) ^ 2 = π := by
  have p := pi_pos
  have img : (fun φ => sin φ ^ 2) '' Ioo 0 (π/2) ⊆ Ioo 0 1 := by
    rintro _ ⟨φ, h, rfl⟩
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2])
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [h.1], h.2⟩
    constructor
    · positivity
    · nlinarith [sin_sq_add_cos_sq φ]
  have key := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := π/2)
    (f := fun φ => sin φ ^ 2) (f' := fun φ => 2 * sin φ * cos φ) (g := g)
    (by fun_prop)
    (fun x _ => by
      have h := (hasDerivAt_sin x).fun_pow 2
      norm_num at h
      exact h.hasDerivWithinAt)
    (by
      rw [min_eq_left (by positivity), max_eq_right (by positivity)]
      intro t ht
      have ht := img ht
      refine ContinuousAt.continuousWithinAt ?_
      have : √(t * (1 - t)) ≠ 0 := (sqrt_pos.mpr (mul_pos ht.1 (by linarith [ht.2]))).ne'
      unfold g
      fun_prop (disch := assumption))
    (by
      refine IntegrableOn.mono_set (t := Icc 0 1) (by
        rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact integrable) ?_
      rintro _ ⟨φ, _, rfl⟩
      exact ⟨by positivity, sin_sq_le_one φ⟩)
    (by
      rw [uIcc_of_le (by positivity), integrableOn_Icc_iff_integrableOn_Ioo]
      exact (integrableOn_const (C := (2:ℝ)) (by simp)).congr_fun
        (fun φ h => (substituted h).symm) measurableSet_Ioo)
  simp only [sin_zero, sin_pi_div_two, Function.comp_def] at key
  norm_num at key
  rw [square, ← key, integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun φ h => substituted h)]
  simp only [MeasureTheory.integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le
    (show 0 ≤ π/2 by positivity)]
  ring

/-- Step 2. Substitute a square in the Gamma integral and use that the function is even. -/
lemma step2 : ∫ x : ℝ, exp (-x ^ 2) = Gamma (1/2) := by
  have even := integral_comp_abs (f := fun x : ℝ => exp (-x ^ 2))
  simp only [sq_abs] at even
  rw [even, Gamma_eq_integral (by norm_num), ← MeasureTheory.integral_const_mul,
    ← integral_comp_rpow_Ioi_of_pos (g := fun t => exp (-t) * t ^ ((1:ℝ)/2 - 1)) (p := 2) two_pos]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx : 0 < x := hx
  have e : (x ^ (2:ℝ)) ^ ((1:ℝ)/2 - 1) = x⁻¹ := by
    rw [← rpow_mul hx.le]; norm_num [rpow_neg_one]
  simp only [smul_eq_mul]
  rw [e, rpow_two, show (2:ℝ) - 1 = 1 by norm_num, rpow_one]
  field_simp

/-- ana.integral.gaussian.proof-by-the-beta-integral. The improper integral of the statement and
the integral over the line, with convergence. -/
theorem gaussian : Integrable (fun x : ℝ => exp (-x ^ 2)) ∧
    ∫ x : ℝ, exp (-x ^ 2) = √π ∧
    Tendsto (fun R : ℝ => ∫ x in (-R)..R, exp (-x ^ 2)) atTop (𝓝 √π) := by
  have value : ∫ x : ℝ, exp (-x ^ 2) = √π := by
    rw [step2, ← step1, sqrt_sq (Gamma_pos_of_pos (by norm_num)).le]
  have int : Integrable (fun x : ℝ => exp (-x ^ 2)) := by
    by_contra h
    rw [integral_undef h] at value
    exact (sqrt_pos.mpr pi_pos).ne value
  refine ⟨int, value, ?_⟩
  rw [← value]
  exact intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id

end Arche.Lessons.SecondProofs.GaussianBeta
