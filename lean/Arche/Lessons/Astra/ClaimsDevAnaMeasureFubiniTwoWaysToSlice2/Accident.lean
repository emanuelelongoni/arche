import Mathlib

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Accident

def f (x y : ℝ) := x * y / (x^2+y^2)^2
abbrev I := Icc (-1:ℝ) 1
abbrev μ := volume.restrict I

lemma section_int (x : ℝ) : Integrable (f x) μ := by
  by_cases e : x = 0
  · rw [e,show f 0 = (fun _ => 0) by funext y; simp [f]]; exact integrable_const _
  have c : Continuous (f x) := by
    exact Continuous.div (f := fun y : ℝ => x * y) (g := fun y => (x^2+y^2)^2)
      (by fun_prop) (by fun_prop) (fun y => by positivity)
  exact c.integrableOn_Icc

lemma section_zero (x : ℝ) : (∫ y, f x y ∂μ) = 0 := by
  have odd : (fun y => f x (-y)) = fun y => -f x y := by funext y; simp [f,neg_div]
  have eq := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (f x)
  rw [odd,intervalIntegral.integral_neg,neg_neg,intervalIntegral.integral_of_le (by norm_num),
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at eq
  change -(∫ y, f x y ∂μ) = ∫ y, f x y ∂μ at eq
  linarith

lemma lower {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    x⁻¹ ≤ 16 * ∫ y, ‖f x y‖ ∂μ := by
  have sub : Icc (x/2) x ⊆ I := Icc_subset_Icc (by linarith) hu
  have int : IntegrableOn (fun y => ‖f x y‖) I volume := (section_int x).norm
  have b : (∫ _ in Icc (x/2) x, (1/(8*x^2))) ≤ ∫ y, ‖f x y‖ ∂μ := by
    refine le_trans ?_ (setIntegral_mono_set int (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ h => sub h))
    refine setIntegral_mono_on (integrableOn_const (by finiteness)) (int.mono_set sub)
      measurableSet_Icc fun y hy => ?_
    rw [Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    have hy0 : 0 < y := by linarith [hy.1]
    rw [f,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (x^2+x^2)^2 := by gcongr; exact hy.2
      _ = x*(x/2)*(8*x^2) := by ring
      _ ≤ _ := by gcongr; exact hy.1
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith)] at b
  calc
    _ = 16 * ((x-x/2)*(1/(8*x^2))) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem certificate :
    Measurable (Function.uncurry f) ∧ f 0 0 = 0 ∧
    (∀ x, Integrable (f x) μ ∧ (∫ y, f x y ∂μ) = 0) ∧
    (∀ y, Integrable (fun x => f x y) μ ∧ (∫ x, f x y ∂μ) = 0) ∧
    Integrable (fun x => ∫ y, f x y ∂μ) μ ∧ Integrable (fun y => ∫ x, f x y ∂μ) μ ∧
    (∫ x, ∫ y, f x y ∂μ ∂μ) = (∫ y, ∫ x, f x y ∂μ ∂μ) ∧
    (∫⁻ z, ‖f z.1 z.2‖ₑ ∂μ.prod μ) = ∞ := by
  have m : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have flip (y : ℝ) : (fun x => f x y) = f y := by funext x; simp [f,mul_comm,add_comm]
  have z (y : ℝ) : (∫ x, f x y ∂μ) = 0 := by rw [flip,section_zero]
  refine ⟨m, by simp [f], fun x => ⟨section_int x,section_zero x⟩,
    fun y => ⟨by rw [flip]; exact section_int y,z y⟩, ?_, ?_, ?_, ?_⟩
  · simp [section_zero]
  · simp [z]
  · simp [section_zero,z]
  by_contra ne
  have i : Integrable (Function.uncurry f) (μ.prod μ) :=
    ⟨m.aestronglyMeasurable, lt_top_iff_ne_top.mpr ne⟩
  have j := ((integrable_prod_iff i.aestronglyMeasurable).mp i).2.const_mul (16:ℝ)
  have k : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo 0 1) volume := by
    have sub : Ioo (0:ℝ) 1 ⊆ I := Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) le_rfl)
    apply (IntegrableOn.mono_set j sub).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx.1)]
    exact lower hx.1 hx.2.le
  have bad := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr k
  norm_num [intervalIntegrable_inv_iff] at bad

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Accident
