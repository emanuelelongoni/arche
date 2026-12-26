import Arche.Lessons.Astra.ProbLine1.Shared

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace Arche.Lessons.Astra.ProbLine1.Chi
open Shared
noncomputable section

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
      exact sq_pos_of_pos hy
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
  rw [← mul_assoc, kernel x hx, mul_assoc]

private def coef (a : ℝ) : ℝ := ((1:ℝ)/2) ^ a / Gamma a

private def weight (a b x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x ∧ x ≤ 1 then ENNReal.ofReal
    (coef a * coef b / coef (a+b) * x^(a-1) * (1-x)^(b-1)) else 0

private lemma scaled {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (x : ℝ) :
    ENNReal.ofReal |q| * (gammaPDF a (1/2) (q*x) * gammaPDF b (1/2) (-(q*x)+q)) =
    gammaPDF (a+b) (1/2) q * weight a b x := by
  by_cases hx : 0 ≤ x
  · by_cases hy : x ≤ 1
    · have hpos : 0 < coef (a+b) := div_pos (by positivity) (Gamma_pos_of_pos (by positivity))
      have hc : 0 < coef a := div_pos (by positivity) (Gamma_pos_of_pos ha)
      have hd : 0 < coef b := div_pos (by positivity) (Gamma_pos_of_pos hb)
      have hz := sub_nonneg.mpr hy
      rw [show -(q*x)+q = q*(1-x) by ring, abs_of_pos hq, weight, if_pos ⟨hx,hy⟩,
        gammaPDF_of_nonneg (mul_nonneg hq.le hx), gammaPDF_of_nonneg (mul_nonneg hq.le hz),
        gammaPDF_of_nonneg hq.le]
      fold coef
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
      rw [gammaPDF_of_neg hn, weight, if_neg (by tauto)]
      simp
  · rw [gammaPDF_of_neg (mul_neg_of_pos_of_neg hq (lt_of_not_ge hx)), weight, if_neg (by tauto)]
    simp
