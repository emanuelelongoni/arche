import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

namespace Arche.Lessons.Astra.AnaIntegrateAnalysis3.Quarter

open MeasureTheory Set Real
open scoped ENNReal

noncomputable def f (x y : ℝ) := (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

private theorem inner_value {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioc (0 : ℝ) 1, f x y) = 1 / (1 + x ^ 2) := by
  have hn (y : ℝ) : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hc : Continuous (f x) := by
    change Continuous (fun y : ℝ => (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2)^2)
    fun_prop (disch := intro y; exact pow_ne_zero 2 (hn y))
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => y / (x ^ 2 + y ^ 2)) _ (hc.intervalIntegrable _ _)]
  · simp [add_comm]
  · intro y _
    have hd := (hasDerivAt_id' y).div
      (((hasDerivAt_id' y).pow 2).const_add (x ^ 2)) (hn y)
    convert hd using 1
    unfold f
    simp only [Pi.pow_apply]
    ring

private theorem lower {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : y ≤ x / 2) :
    12 / (25 * x ^ 2) ≤ f x y := by
  have h₁ : y ^ 2 ≤ x ^ 2 / 4 := by nlinarith
  have h₂ : (x ^ 2 + y ^ 2)^2 ≤ (5 / 4 * x ^ 2)^2 := by
    gcongr
    linarith
  unfold f
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg x)]

private theorem estimate {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ENNReal.ofReal (6 / (25 * x)) ≤ ∫⁻ y in Ioc (0 : ℝ) 1, ‖f x y‖ₑ := by
  have hp := hx.1
  calc
    _ = ∫⁻ _y in Ioc (0 : ℝ) (x / 2), ENNReal.ofReal (12 / (25 * x ^ 2)) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      norm_num
    _ ≤ ∫⁻ y in Ioc (0 : ℝ) (x / 2), ‖f x y‖ₑ := by
      refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
      have hl := lower hp hy.1.le hy.2
      rw [Real.eNorm_eq_ofReal (le_trans (by positivity) hl)]
      exact ENNReal.ofReal_le_ofReal hl
    _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc_right (by linarith [hx.2]))

private theorem comparison :
    (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (6 / (25 * x))) = ∞ := by
  by_contra h
  have hi : Integrable (fun x : ℝ => 6 / (25 * x)) (volume.restrict (Ioc 0 1)) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr h)⟩
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    have hp := hx.1
    exact (Real.eNorm_eq_ofReal (by positivity : 0 ≤ 6 / (25 * x))).le
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have he : (fun x : ℝ => 25 / 6 * (6 / (25 * x))) = fun x => x⁻¹ := by
      ext x
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [← he]
    exact hi.const_mul (25 / 6 : ℝ)
  simp [intervalIntegrable_inv_iff] at hinv

theorem certificate :
    (∫ x in Ioc (0 : ℝ) 1, ∫ y in Ioc (0 : ℝ) 1, f x y) = π / 4 ∧
    (∫ y in Ioc (0 : ℝ) 1, ∫ x in Ioc (0 : ℝ) 1, f x y) = -(π / 4) ∧
    (∫⁻ x in Ioc (0 : ℝ) 1, ∫⁻ y in Ioc (0 : ℝ) 1, ‖f x y‖ₑ) = ∞ ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Icc 0 (x / 2), 12 / (25 * x ^ 2) ≤ f x y) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (6 / (25 * x)) ≤ ∫⁻ y in Ioc (0 : ℝ) 1, ‖f x y‖ₑ) ∧
    (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (6 / (25 * x))) = ∞ := by
  have a : (∫ x in Ioc (0 : ℝ) 1, ∫ y in Ioc (0 : ℝ) 1, f x y) = π / 4 := by
    calc
      _ = ∫ x in Ioc (0 : ℝ) 1, 1 / (1 + x ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioc fun _ hx => inner_value hx.1
      _ = _ := by
        rw [← intervalIntegral.integral_of_le zero_le_one, integral_one_div_one_add_sq,
          arctan_one, arctan_zero, sub_zero]
  have b : (∫ y in Ioc (0 : ℝ) 1, ∫ x in Ioc (0 : ℝ) 1, f x y) = -(π / 4) := by
    have anti (x y : ℝ) : f x y = -f y x := by unfold f; rw [← neg_div, neg_sub, add_comm]
    conv_lhs =>
      arg 2; ext y; arg 2; ext x
      rw [anti]
    simp only [integral_neg, a]
  refine ⟨a, b, ?_, fun _ hx _ hy => lower hx.1 hy.1 hy.2, fun _ hx => estimate hx, comparison⟩
  have hm : Measurable (Function.uncurry f) := by
    change Measurable (fun z : ℝ × ℝ => (z.1 ^ 2 - z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2)
    fun_prop
  by_contra h
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hi : Integrable (Function.uncurry f) (μ.prod μ) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    exact lt_top_iff_ne_top.mpr h
  have he := integral_integral_swap hi
  unfold μ at he
  rw [a, b] at he
  linarith [Real.pi_pos]

end Arche.Lessons.Astra.AnaIntegrateAnalysis3.Quarter
