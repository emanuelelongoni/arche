import Mathlib
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Golden

lemma value (s : ℝ) (h : (1/2:ℝ)^s + (1/4:ℝ)^s = 1) :
    (2:ℝ)^s = (1 + Real.sqrt 5)/2 := by
  rw [one_div,one_div,Real.inv_rpow (by norm_num),Real.inv_rpow (by norm_num),
    show (4:ℝ) = 2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num)] at h
  have p : 0 < (2:ℝ)^s := by positivity
  field_simp at h
  have r := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have t : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show ((2:ℝ)^s - (1+Real.sqrt 5)/2) * (2^s - (1-Real.sqrt 5)/2) = 0 by
    nlinarith)).resolve_right
  linarith

theorem certificate :
    (∃! s : ℝ, (1/2:ℝ)^s + (1/4:ℝ)^s = 1) ∧
    ∀ s : ℝ, (1/2:ℝ)^s + (1/4:ℝ)^s = 1 → (2:ℝ)^s = (1 + Real.sqrt 5)/2 := by
  let g := (1 + Real.sqrt 5)/2
  have hg : 0 < g := by unfold g; positivity
  have e : (2:ℝ)^Real.logb 2 g = g := Real.rpow_logb two_pos (by norm_num) hg
  refine ⟨⟨Real.logb 2 g,?_,fun s h => (Real.rpow_right_inj two_pos (by norm_num)).mp
    ((value s h).trans e.symm)⟩,value⟩
  dsimp only
  rw [one_div,one_div,Real.inv_rpow (by norm_num),Real.inv_rpow (by norm_num),
    show (4:ℝ) = 2*2 by norm_num,Real.mul_rpow (by norm_num) (by norm_num),e]
  field_simp
  unfold g
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Golden
