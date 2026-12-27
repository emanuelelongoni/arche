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
  · simp [table, h]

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
    simpa [cell, h] using strip 0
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
