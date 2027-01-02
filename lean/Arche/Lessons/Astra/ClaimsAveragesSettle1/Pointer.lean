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
    field_simp [hn]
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


lemma cauchy_mass (s : Set ℝ) (hs : MeasurableSet s) :
    cauchyMeasure 0 1 s = ENNReal.ofReal π⁻¹ * volume (arctan '' s) := by
  have h := lintegral_deriv_eq_volume_image_of_monotoneOn hs
    (fun x _ => (hasDerivAt_arctan' x).hasDerivWithinAt) (arctan_mono.monotoneOn s)
  rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero, withDensity_apply _ hs, ← h,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro x
  simp [cauchyPDF_def, cauchyPDFReal_def', ENNReal.ofReal_mul (by positivity : 0 ≤ π⁻¹)]

def angles : Measure ℝ := ENNReal.ofReal π⁻¹ • volume.restrict (Ioo (-(π/2)) (π/2))

lemma arctan_map : (cauchyMeasure 0 1).map arctan = angles := by
  ext s hs
  rw [Measure.map_apply continuous_arctan.measurable hs,
    cauchy_mass _ (continuous_arctan.measurable hs), image_preimage_eq_inter_range,
    range_arctan, angles, smul_apply, Measure.restrict_apply hs]
  rfl

def star (x : ℝ) : ℂ := (1+I*x)/(1-I*x)
def turn (θ : ℝ) : ℂ := Complex.exp ((↑(2*θ) : ℂ)*I)

lemma star_eq : star = turn ∘ arctan := by
  funext x
  have h (y : ℝ) : Complex.exp (↑(arctan y)*I) =
      (1 + I*y) / ↑(√(1+y^2)) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_arctan, sin_arctan]
    push_cast
    ring
  have hz := h (-x)
  rw [arctan_neg, Complex.ofReal_neg, neg_mul, Complex.ofReal_neg, mul_neg,
    ← sub_eq_add_neg, neg_sq] at hz
  have hn : (↑(√(1+x^2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Function.comp_apply, turn, show (↑(2*arctan x) : ℂ)*I =
    ↑(arctan x)*I - -(↑(arctan x)*I) by push_cast; ring, Complex.exp_sub, h, hz, star,
    div_div_div_cancel_right₀ hn]

def avg {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) := (∑ i, X i ω) / (n : ℝ)

theorem certificate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hd : ∀ i, P.map (X i) = cauchyMeasure 0 1) :
    P.map (avg X) = cauchyMeasure 0 1 ∧ P.map (star ∘ avg X) = angles.map turn := by
  have hs : Measurable (fun ω => ∑ i, X i ω) := by fun_prop
  have hav : P.map (avg X) = cauchyMeasure 0 1 := by
    apply Measure.ext_of_charFun
    funext t
    unfold avg; simp only [div_eq_inv_mul]
    rw [charFun_map_mul_comp hs.aemeasurable, hi.charFun_map_fun_sum_eq_prod
      (fun i => (hm i).aemeasurable)]
    simp only [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.pow_apply,
      characteristic, ← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    have hp : (0:ℝ) < n := by positivity
    rw [abs_mul, abs_inv, abs_of_pos hp, show (n:ℝ) * -((n:ℝ)⁻¹ * |t|) = -|t| by field_simp]
  refine ⟨hav, ?_⟩
  have hmav : Measurable (avg X) := by unfold avg; fun_prop
  have hturn : Measurable turn := by unfold turn; fun_prop
  rw [star_eq, ← Measure.map_map (hturn.comp continuous_arctan.measurable) hmav, hav,
    ← Measure.map_map hturn continuous_arctan.measurable, arctan_map]

end

end Arche.Lessons.Astra.ClaimsAveragesSettle1.Pointer
