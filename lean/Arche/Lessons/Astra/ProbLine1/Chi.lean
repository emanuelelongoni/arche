import Arche.Lessons.Astra.ProbLine1.Shared

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace Arche.Lessons.Astra.ProbLine1.Chi
open Shared
noncomputable section

/-- The squared length is the sum of independent squared standard normals. -/
theorem iid (k : ℕ) : chi k = (Measure.pi (fun _ : Fin k => gaussianReal 0 1)).map
    (fun z => ∑ i, (z i)^2) := by
  rw [chi, ← map_pi_eq_stdGaussian (ι := Fin k), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, EuclideanSpace.real_norm_sq_eq]

theorem integrable (k : ℕ) : Integrable id (chi k) := by
  rw [chi, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (IsGaussian.memLp_two_id (μ := stdGaussian (space k))).norm.integrable_sq

theorem mean (k : ℕ) : (∫ q, q ∂chi k) = k := by
  have one : (∫ x, x^2 ∂gaussianReal 0 1) = 1 := by
    have e := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at e
    simpa using e
  let G := fun _ : Fin k => gaussianReal 0 1
  have mp (i : Fin k) := measurePreserving_eval G i
  have e (i : Fin k) : (∫ z, (z i)^2 ∂Measure.pi G) = 1 := by
    have ee : (Measure.pi G).map (Function.eval i) = gaussianReal 0 1 := (mp i).map_eq
    conv_rhs => rw [← one, ← ee, integral_map (mp i).measurable.aemeasurable (by fun_prop)]
  rw [iid, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), integral_finsetSum]
  · simp [show (fun _ : Fin k => gaussianReal 0 1) = G by rfl, e]
  · intro i _
    exact ((IsGaussian.memLp_two_id (μ := G i)).comp_measurePreserving (mp i)).integrable_sq

private def square := (gaussianReal 0 1).map (fun x => x^2)

private theorem add_square (k : ℕ) : chi (k+1) = square ∗ chi k := by
  let G := fun _ : Fin (k+1) => gaussianReal 0 1
  have mp := measurePreserving_piFinSuccAbove G 0
  rw [iid, iid, square, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rw [← mp.map_eq, Measure.map_map (by fun_prop) mp.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  rw [Fin.sum_univ_succ]
  simp [Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]

private lemma mg (a : ℝ) : Measurable (gammaPDF a (1/2)) :=
  (measurable_gammaPDFReal _ _).ennreal_ofReal

private lemma kernel (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal |2*x| * gammaPDF (1/2) (1/2) (x^2) = 2 * gaussianPDF 0 1 x := by
  rw [gammaPDF_of_nonneg (sq_nonneg _), abs_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), gaussianPDF,
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (1:ℝ)/2 - 1 = -(1/2) by norm_num, Real.rpow_neg (sq_nonneg _),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
    Real.sqrt_one, Real.sqrt_sq_eq_abs, abs_of_pos hx, Real.Gamma_one_half_eq]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show -(1/2 * x^2) = -(x^2) / 2 by ring]
  field_simp

/-- Fold the negative half-line onto the positive half-line, then put q = x². -/
private lemma square_law : square = gammaMeasure (1/2) (1/2) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let F (x : ℝ) := gaussianPDF 0 1 x * f (x^2)
  let H (q : ℝ) := gammaPDF (1/2) (1/2) q * f q
  rw [square, lintegral_map hf (by fun_prop), gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (show Measurable (fun x : ℝ => f (x^2)) by fun_prop),
    gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (mg _) hf]
  change (∫⁻ x, F x) = ∫⁻ q, H q
  have Hpos : (∫⁻ q, H q) = ∫⁻ q in Ioi (0 : ℝ), H q := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    rcases hx.lt_or_gt with h | h
    · simp [H, Set.indicator_of_notMem, not_lt.mpr h.le, gammaPDF_of_neg h]
    · exact (Set.indicator_of_mem h H).symm
  have sym : (∫⁻ x in (Ioi (0 : ℝ))ᶜ, F x) = ∫⁻ x in Ioi (0 : ℝ), F x := by
    rw [← lintegral_indicator measurableSet_Ioi.compl, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self ((Ioi (0 : ℝ)).indicator F)]
    apply lintegral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    rcases hx.lt_or_gt with h | h
    · simp [Set.indicator, h, not_lt.mpr h.le, F, gaussianPDF, gaussianPDFReal]
    · simp [Set.indicator, h, not_lt.mpr h.le]
  have im : (fun x : ℝ => x^2) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact sq_pos_of_pos (show (0:ℝ) < y from hy)
    · intro hx
      exact ⟨√x, Real.sqrt_pos.mpr hx, Real.sq_sqrt (le_of_lt hx)⟩
  have sub := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun x : ℝ => x^2) (f' := fun x => 2*x) (measurableSet_Ioi (a := 0))
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := Ioi 0))
    (fun x hx y hy => (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp) H
  rw [im] at sub
  rw [Hpos, sub, ← lintegral_add_compl F measurableSet_Ioi, sym, ← two_mul,
    ← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp [H, F]
  rw [← mul_assoc, ← mul_assoc, kernel x hx]

private def coef (a : ℝ) : ℝ := ((1:ℝ)/2) ^ a / Gamma a

private def weight (a b x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal
    (coef a * coef b / coef (a+b) * x^(a-1) * (1-x)^(b-1)) else 0

/-- Substitution s = qx leaves a weight independent of q, supported on [0,1]. -/
private lemma scaled {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (x : ℝ) :
    ENNReal.ofReal |q| * (gammaPDF a (1/2) (q*x) * gammaPDF b (1/2) (-(q*x)+q)) =
    gammaPDF (a+b) (1/2) q * weight a b x := by
  by_cases hx : 0 ≤ x
  · by_cases hy : x ≤ 1
    · have hpos : 0 < coef (a+b) := div_pos (by positivity) (Gamma_pos_of_pos (by positivity))
      have hc : 0 < coef a := div_pos (by positivity) (Gamma_pos_of_pos ha)
      have hd : 0 < coef b := div_pos (by positivity) (Gamma_pos_of_pos hb)
      have hz := sub_nonneg.mpr hy
      rw [show -(q*x)+q = q*(1-x) by ring, abs_of_pos hq, weight, ite_eq_left ⟨hx,hy⟩,
        gammaPDF_of_nonneg (mul_nonneg hq.le hx), gammaPDF_of_nonneg (mul_nonneg hq.le hz),
        gammaPDF_of_nonneg hq.le]
      rw [← coef, ← coef, ← coef]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hq.le hx, Real.mul_rpow hq.le hz,
        show q^(a+b-1) = q * q^(a-1) * q^(b-1) by
          conv_rhs => lhs; lhs; rw [← Real.rpow_one q]
          rw [← Real.rpow_add hq, ← Real.rpow_add hq]
          congr 1
          ring,
        show -(1/2 * q) = -(1/2 * (q*x)) + -(1/2 * (q*(1-x))) by ring, Real.exp_add]
      field_simp
    · have hn : -(q*x)+q < 0 := by nlinarith
      rw [gammaPDF_of_neg hn, weight, ite_eq_right (by tauto)]
      simp
  · rw [gammaPDF_of_neg (mul_neg_of_pos_of_neg hq (lt_of_not_ge hx)), weight, ite_eq_right (by tauto)]
    simp

/-- The convolution is proportional to the new gamma density. Total mass fixes the constant. -/
private lemma convolution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gammaMeasure a (1/2) ∗ gammaMeasure b (1/2) = gammaMeasure (a+b) (1/2) := by
  have := isProbabilityMeasure_gammaMeasure ha (show (0 : ℝ) < 1/2 by norm_num)
  have := isProbabilityMeasure_gammaMeasure hb (show (0 : ℝ) < 1/2 by norm_num)
  have := isProbabilityMeasure_gammaMeasure (add_pos ha hb) (show (0 : ℝ) < 1/2 by norm_num)
  let C := ∫⁻ x, weight a b x
  have he : gammaMeasure a (1/2) ∗ gammaMeasure b (1/2) =
      C • gammaMeasure (a+b) (1/2) := by
    unfold gammaMeasure
    rw [conv_withDensity_eq_lconvolution (mg _) (mg _), ← withDensity_smul C (mg _)]
    apply withDensity_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with q hq
    rw [lconvolution_def, Pi.smul_apply, smul_eq_mul]
    rcases hq.lt_or_gt with h | h
    · rw [gammaPDF_of_neg h, mul_zero]
      conv_rhs => rw [← lintegral_zero (μ := (volume : Measure ℝ))]
      exact lintegral_congr fun x => by
        rcases lt_or_ge x 0 with hx | hx
        · rw [gammaPDF_of_neg hx, zero_mul]
        · rw [gammaPDF_of_neg (show -x+q < 0 by linarith), mul_zero]
    · have changeVar := lintegral_image_eq_lintegral_abs_deriv_mul
        (f := fun x : ℝ => q*x) (f' := fun _ => q) MeasurableSet.univ
        (fun x _ => by simpa using (hasDerivAt_id' x).const_mul q |>.hasDerivWithinAt (s := univ))
        (fun _ _ _ _ => mul_left_cancel₀ h.ne')
        (fun s => gammaPDF a (1/2) s * gammaPDF b (1/2) (-s+q))
      have image : (fun x : ℝ => q*x) '' univ = univ := by
        ext t
        exact ⟨fun _ => trivial, fun _ => ⟨t/q, trivial, by field_simp⟩⟩
      rw [image, Measure.restrict_univ] at changeVar
      rw [changeVar, mul_comm C]
      unfold C
      rw [← lintegral_const_mul' _ _ (show gammaPDF (a+b) (1/2) q ≠ ∞ from ENNReal.ofReal_ne_top)]
      exact lintegral_congr (scaled ha hb h)
  have hc := congrArg (fun μ : Measure ℝ => μ univ) he
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one] at hc
  rw [he, ← hc, one_smul]

/-- Step 1 of prob.line.student.proof. The shape is k/2 and the rate is 1/2. -/
theorem density (k : ℕ) (hk : 0 < k) : chi k = gammaMeasure ((k:ℝ)/2) (1/2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have zero : chi 0 = Measure.dirac 0 := by simp [iid, Measure.map_const]
    have : IsProbabilityMeasure square := (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (show Measurable (fun x : ℝ => x^2) by fun_prop))).mpr inferInstance
    rw [add_square 0, zero, Measure.conv_dirac_zero, square_law, Nat.cast_one]
  | succ k hk ih =>
    rw [add_square, square_law, ih, convolution (by norm_num) (by positivity)]
    push_cast
    congr 1
    ring

theorem pdf (k : ℕ) {q : ℝ} (hq : 0 < q) :
    gammaPDF ((k:ℝ)/2) (1/2) q =
      ENNReal.ofReal (1 / (2 ^ ((k:ℝ)/2) * Gamma ((k:ℝ)/2)) *
        q ^ ((k:ℝ)/2 - 1) * exp (-q/2)) := by
  rw [gammaPDF_of_nonneg hq.le, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
    div_div, show -(1/2 * q) = -q/2 by ring]

end
end Arche.Lessons.Astra.ProbLine1.Chi
