import Mathlib

namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Pointer

open MeasureTheory ProbabilityTheory Set Real Filter
open Complex (I)
open scoped FourierTransform ENNReal

noncomputable section

private def kernel (t : ℝ) : ℂ := Complex.exp (↑(-2*π*|t|) : ℂ)

private lemma split (g : ℝ → ℂ) {a b : ℂ} (ha : 0 < a.re) (hb : b.re < 0)
    (hl : ∀ t : ℝ, t ≤ 0 → g t = Complex.exp (a * t))
    (hr : ∀ t : ℝ, 0 < t → g t = Complex.exp (b * t)) :
    Integrable g ∧ (∫ t, g t) = 1/a + (-1)/b := by
  have hi : Integrable g := by
    rw [← integrableOn_univ, ← union_compl_self (Iic (0 : ℝ)), compl_Iic, integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Iic ha 0).congr_fun (fun t ht => (hl t ht).symm)
      measurableSet_Iic, (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun
      (fun t ht => (hr t ht).symm) measurableSet_Ioi⟩
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic (show EqOn g (fun t : ℝ => Complex.exp (a*t)) (Iic 0)
      from fun t ht => hl t ht),
    setIntegral_congr_fun measurableSet_Ioi (show EqOn g (fun t : ℝ => Complex.exp (b*t)) (Ioi 0)
      from fun t ht => hr t ht),
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb]
  simp

private lemma transform : 𝓕 kernel = fun x => (cauchyPDFReal 0 1 x : ℂ) := by
  funext x
  rw [fourier_real_eq_integral_exp_smul]
  let a : ℂ := 2*π - 2*π*x*I
  let b : ℂ := -2*π - 2*π*x*I
  have ha : 0 < a.re := by simp [a]; positivity
  have hb : b.re < 0 := by simp [b]; linarith [pi_pos]
  refine (split _ ha hb ?_ ?_).2.trans ?_
  · intro t ht
    rw [smul_eq_mul, kernel, ← Complex.exp_add, abs_of_nonpos ht]
    unfold a
    push_cast
    congr 1
    ring
  · intro t ht
    rw [smul_eq_mul, kernel, ← Complex.exp_add, abs_of_pos ht]
    unfold b
    push_cast
    congr 1
    ring
  · have na : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl 0 ha
    have nb : b ≠ 0 := fun h => by rw [h] at hb; exact lt_irrefl 0 hb
    simp only [cauchyPDFReal_def', NNReal.coe_one, inv_one, mul_one, div_one]
    have hn : (↑(1+x^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast at hn ⊢
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    field_simp
    unfold a b
    ring_nf
    simp only [Complex.I_sq]
    ring

private lemma characteristic (t : ℝ) :
    charFun (cauchyMeasure 0 1) t = (Real.exp (-|t|) : ℝ) := by
  have hk : Integrable kernel := by
    refine (split kernel (a := ↑(2*π : ℝ)) (b := ↑(-2*π : ℝ))
      (by rw [Complex.ofReal_re]; positivity) (by rw [Complex.ofReal_re]; linarith [pi_pos])
      ?_ ?_).1
    · intro s hs; rw [kernel, abs_of_nonpos hs]; push_cast; congr 1; ring
    · intro s hs; rw [kernel, abs_of_pos hs, Complex.ofReal_mul]
  have hf : Integrable (𝓕 kernel) := by
    rw [transform]
    exact (integrable_cauchyPDFReal (γ := 1) 0).ofReal
  have h := hk.fourierInv_fourier_eq hf
    (show ContinuousAt kernel (t/(2*π)) by unfold kernel; fun_prop)
  rw [fourierInv_eq_fourier_neg, transform, fourier_real_eq_integral_exp_smul,
    kernel, abs_div, abs_of_pos (show 0 < 2*π by positivity),
    show -2*π*(|t|/(2*π)) = -|t| by field_simp] at h
  rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), Complex.ofReal_exp, ← h]
  apply integral_congr_ae
  filter_upwards with x
  rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero x).le,
    Complex.real_smul, smul_eq_mul, mul_comm, show -2*π*x*-(t/(2*π)) = t*x by field_simp]
  push_cast
  rfl

