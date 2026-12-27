import Mathlib

open MeasureTheory Real Set Function
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Safe

noncomputable section

def cell (k : ℤ) (x : ℝ) : ℝ := if ⌊x⌋ = k then 1 else 0

lemma strip (k : ℤ) : Integrable (cell k) ∧ (∫ x, cell k x) = 1 := by
  have e : cell k = (Ico (k : ℝ) (k + 1)).indicator (1 : ℝ → ℝ) := by
    ext x
    simp [cell, indicator, Int.floor_eq_iff]
  rw [e, integrable_indicator_iff measurableSet_Ico, integral_indicator_one measurableSet_Ico]
  exact ⟨integrableOn_const (by simp), by simp [volume_real_Ico]⟩

def table (x y : ℝ) : ℝ :=
  if 0 ≤ ⌊x⌋ then cell ⌊x⌋ y - cell (⌊x⌋ + 1) y else 0

lemma row (x : ℝ) : Integrable (table x) ∧ (∫ y, table x y) = 0 := by
  by_cases h : 0 ≤ ⌊x⌋
  · simp only [show table x = fun y => cell ⌊x⌋ y - cell (⌊x⌋ + 1) y by ext; simp [table, h]]
    exact ⟨(strip _).1.sub (strip _).1, by rw [integral_sub (strip _).1 (strip _).1,
      (strip _).2, (strip _).2, sub_self]⟩
  · rw [show table x = (0 : ℝ → ℝ) by ext; simp [table, h]]
    simp

lemma col (y : ℝ) : Integrable (fun x => table x y) ∧ (∫ x, table x y) = cell 0 y := by
  rcases lt_trichotomy ⌊y⌋ 0 with h | h | h
  · have e : (fun x => table x y) = (0 : ℝ → ℝ) := by
      ext x
      simp only [table, cell, Pi.zero_apply]
      split_ifs <;> first | norm_num1; done | omega
    rw [e]
    simp [cell, h.ne]
  · have e : (fun x => table x y) = cell 0 := by
      ext x
      simp only [table, cell, h]
      split_ifs <;> first | norm_num1; done | omega
    rw [e]
    rw [show cell 0 y = 1 by simp [cell, h]]
    exact strip 0
  · have e : (fun x => table x y) = fun x => cell ⌊y⌋ x - cell (⌊y⌋ - 1) x := by
      ext x
      simp only [table, cell]
      split_ifs <;> first | norm_num1; done | omega
    rw [e]
    exact ⟨(strip _).1.sub (strip _).1, by rw [integral_sub (strip _).1 (strip _).1,
      (strip _).2, (strip _).2, sub_self]; simp [cell, h.ne']⟩

def exampleFn (x y : ℝ) := (x - y) * exp (-x - y)

def Same (f : ℝ → ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  Integrable (uncurry f) (μ.prod μ) ∧
  (∫ x, ∫ y, f x y ∂μ ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂μ

lemma decay : Same exampleFn (volume.restrict (Ioi 0)) := by
  have a := integrableOn_exp_neg_Ioi 0
  have b : IntegrableOn (fun x : ℝ => exp (-x) * x) (Ioi 0) := by
    simpa [show (2:ℝ) - 1 = 1 by norm_num] using GammaIntegral_convergent (show (0:ℝ) < 2 by norm_num)
  have e : Integrable (uncurry exampleFn)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    apply ((b.mul_prod a).sub (a.mul_prod b)).congr
    filter_upwards with x
    simp only [uncurry, exampleFn, Pi.sub_apply, sub_eq_add_neg, exp_add]
    ring
  exact ⟨e, integral_integral_swap e⟩

theorem certificate :
    (∀ f : ℝ → ℝ → ℝ≥0∞, Measurable (uncurry f) →
      (∫⁻ x, ∫⁻ y, f x y) = ∫⁻ y, ∫⁻ x, f x y) ∧
    (∀ f : ℝ → ℝ → ℝ, AEStronglyMeasurable (uncurry f)
      ((volume.restrict (Icc 0 1)).prod (volume.restrict (Icc 0 1))) →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x y| ≤ 100) →
      Same f (volume.restrict (Icc 0 1))) ∧
    (Measurable (uncurry table) ∧ (∀ x y, |table x y| ≤ 1) ∧
      (∀ x, Integrable (table x)) ∧ (∀ y, Integrable (fun x => table x y)) ∧
      Integrable (fun x => ∫ y, table x y) ∧ Integrable (fun y => ∫ x, table x y) ∧
      (∫ x, ∫ y, table x y) = 0 ∧ (∫ y, ∫ x, table x y) = 1) ∧
    Same exampleFn (volume.restrict (Ioi 0)) := by
  refine ⟨fun _ h => lintegral_lintegral_swap h.aemeasurable, ?_, ?_, decay⟩
  · intro f hf bound
    have hi : Integrable (uncurry f)
        ((volume.restrict (Icc 0 1)).prod (volume.restrict (Icc 0 1))) := by
      refine (integrable_const (100 : ℝ)).mono' hf ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
      rw [norm_eq_abs]
      exact bound _ hz.1 _ hz.2
    exact ⟨hi, integral_integral_swap hi⟩
  · refine ⟨?_, ?_, fun x => (row x).1, fun y => (col y).1, ?_, ?_, ?_, ?_⟩
    · unfold uncurry table cell
      apply Measurable.ite (measurableSet_le measurable_const (by fun_prop)) _ measurable_const
      apply Measurable.sub <;> apply Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const measurable_const
    · intro x y
      unfold table cell
      split_ifs <;> norm_num
    · simp_rw [show ∀ x, (∫ y, table x y) = 0 from fun x => (row x).2]
      exact integrable_zero _ _ _
    · simp_rw [show ∀ y, (∫ x, table x y) = cell 0 y from fun y => (col y).2]
      exact (strip 0).1
    · simp [show ∀ x, (∫ y, table x y) = 0 from fun x => (row x).2]
    · simp_rw [show ∀ y, (∫ x, table x y) = cell 0 y from fun y => (col y).2]
      exact (strip 0).2

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Safe
