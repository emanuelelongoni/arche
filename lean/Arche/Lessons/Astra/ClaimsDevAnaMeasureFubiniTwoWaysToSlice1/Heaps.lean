import Mathlib
open MeasureTheory Set Real
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Heaps
noncomputable section

abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)
def f (x y : ℝ) := (x^2 - y^2) / (x^2 + y^2)^2
def cut (r x y : ℝ) := if r^2 ≤ x^2 + y^2 then f x y else 0

private lemma skew (x y : ℝ) : f y x = -f x y := by
  unfold f
  rw [add_comm (y^2), ← neg_div, neg_sub]

private lemma cont {x : ℝ} (hx : 0 < x) : Continuous (f x) :=
  by
    have a : Continuous (fun y : ℝ => x^2 - y^2) := by fun_prop
    have b : Continuous (fun y : ℝ => (x^2 + y^2)^2) := by fun_prop
    exact a.div b (by intro y; dsimp; positivity)

private lemma sectionIntegral {x : ℝ} (hx : 0 < x) (u : ℝ) (hu : 0 ≤ u) :
    ∫ y in Ioc 0 u, f x y = u / (x^2 + u^2) := by
  rw [← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => y / (x^2 + y^2))
      _ ((cont hx).intervalIntegrable 0 u)]
  · simp
  · intro t _
    convert (hasDerivAt_id' t).div (((hasDerivAt_id' t).pow 2).const_add (x^2))
      (by change x^2 + t^2 ≠ 0; positivity) using 1
    unfold f
    simp only [Pi.pow_apply]
    ring

private lemma positive {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∫ y, max (f x y) 0 ∂μ) = 1 / (2*x) := by
  have h := hx.1
  calc
    _ = ∫ y in Ioc (0 : ℝ) 1, (Ioc 0 x).indicator (f x) y := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      by_cases hyx : y ≤ x
      · rw [indicator_of_mem (show y ∈ Ioc 0 x from ⟨hy.1, hyx⟩), max_eq_left]
        exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy.1.le hyx 2)) (sq_nonneg _)
      · rw [indicator_of_notMem (show y ∉ Ioc 0 x from fun p => hyx p.2), max_eq_right]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (pow_le_pow_left₀ h.le (le_of_not_ge hyx) 2)) (sq_nonneg _)
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr
        (Ioc_subset_Ioc_right hx.2), sectionIntegral h _ h.le]
      field_simp
      ring

private lemma infinite : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂μ ∂μ) = ∞ := by
  have eq : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂μ ∂μ) =
      ∫⁻ x, ENNReal.ofReal (1 / (2*x)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
    have hi : Integrable (fun y => max (f x y) 0) μ :=
      ((cont hx.1).max continuous_const).integrableOn_Ioc
    rw [← positive hx, ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun y => le_max_right _ _)]
    simp [ENNReal.ofReal_max]
  rw [eq]
  by_contra h
  have hi : Integrable (fun x : ℝ => 1 / (2*x)) μ := by
    refine ⟨by apply Measurable.aestronglyMeasurable; fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr (lt_top_iff_ne_top.mpr h)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg zero_le_one (mul_nonneg (by norm_num) hx.1.le)
  have hu : Integrable (fun x : ℝ => x⁻¹) μ := by
    convert hi.const_mul 2 using 1
    ext x
    by_cases hx : x = 0
    · simp [hx]
    field_simp
  have hs := intervalIntegrable_inv_iff.mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr hu)
  simp at hs

private lemma cutIntegrable {r : ℝ} (hr : 0 < r) :
    Integrable (Function.uncurry (cut r)) (μ.prod μ) := by
  apply (integrable_const (2 / (r^2)^2 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry cut f
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      (by fun_prop) measurable_const
  unfold μ
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  obtain ⟨x, y⟩ := p
  have hx : x ∈ Ioc (0 : ℝ) 1 := hp.1
  have hy : y ∈ Ioc (0 : ℝ) 1 := hp.2
  change ‖cut r x y‖ ≤ 2 / (r^2)^2
  unfold cut
  split_ifs with h
  · rw [Real.norm_eq_abs, f, abs_div, abs_of_nonneg (sq_nonneg (x^2+y^2))]
    apply div_le_div₀ (by norm_num) _ (by positivity) (pow_le_pow_left₀ (sq_nonneg _) h 2)
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  · rw [norm_zero]
    positivity

theorem certificate :
    (∀ x ∈ Ioc (0 : ℝ) 1, (∫ y, f x y ∂μ) = 1 / (1 + x^2)) ∧
    (∫ x, ∫ y, f x y ∂μ ∂μ) = π / 4 ∧
    (∫ y, ∫ x, f x y ∂μ ∂μ) = -(π / 4) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, (∫ y, max (f x y) 0 ∂μ) = 1 / (2*x)) ∧
    (∫⁻ p, ENNReal.ofReal (f p.1 p.2) ∂μ.prod μ) = ∞ ∧
    (∫⁻ p, ENNReal.ofReal (-f p.1 p.2) ∂μ.prod μ) = ∞ ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, (∫ x, ∫ y, cut r x y ∂μ ∂μ) = 0 ∧
      (∫ y, ∫ x, cut r x y ∂μ ∂μ) = 0 := by
  have hs : ∀ x ∈ Ioc (0 : ℝ) 1, (∫ y, f x y ∂μ) = 1 / (1 + x^2) := by
    intro x hx
    unfold μ
    rw [sectionIntegral hx.1 1 zero_le_one, one_pow, add_comm]
  have hi : (∫ x, ∫ y, f x y ∂μ ∂μ) = π / 4 := by
    unfold μ at *
    rw [setIntegral_congr_fun measurableSet_Ioc hs, ← intervalIntegral.integral_of_le zero_le_one,
      integral_one_div_one_add_sq, arctan_one, arctan_zero, sub_zero]
  refine ⟨hs, hi, ?_, fun _ h => positive h, ?_, ?_, ?_⟩
  · rw [← hi]
    simp_rw [← integral_neg, show ∀ x y, -f x y = f y x from fun x y => (skew x y).symm]
  · rw [lintegral_prod _ (by unfold f; fun_prop)]
    exact infinite
  · rw [lintegral_prod_symm _ (by unfold f; fun_prop)]
    simp only [show ∀ x y, -f x y = f y x from fun x y => (skew x y).symm]
    exact infinite
  · intro r hr
    have he := integral_integral_swap (f := cut r) (cutIntegrable hr.1)
    have hsk : ∀ x y, -cut r x y = cut r y x := by
      intro x y
      unfold cut
      rw [add_comm (x^2), skew x y]
      split <;> simp
    have hneg : -(∫ x, ∫ y, cut r x y ∂μ ∂μ) = (∫ y, ∫ x, cut r x y ∂μ ∂μ) := by
      simp_rw [← integral_neg, hsk]
    constructor <;> linarith
end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice1.Heaps
