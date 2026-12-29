import Mathlib

namespace Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Real

/-- The parameter of the two texts (the reciprocal of the golden ratio). -/
def phi : ℝ := (√5 - 1) / 2

lemma inv_ratio : goldenRatio⁻¹ = phi := by
  rw [inv_goldenRatio]
  unfold goldenConj phi
  ring

lemma ratio_mul : goldenRatio * phi = 1 := by
  rw [← inv_ratio, mul_inv_cancel₀ goldenRatio_ne_zero]

lemma phi_pos : 0 < phi := inv_ratio ▸ inv_pos.mpr goldenRatio_pos

lemma phi_lt : phi < 1 := by
  rw [← inv_ratio]
  exact inv_lt_one_of_one_lt₀ one_lt_goldenRatio

lemma square : phi ^ 2 = 1 - phi := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

lemma ratio : goldenRatio = 1 / phi := by
  rw [eq_div_iff phi_pos.ne', ratio_mul]

def bits (p : ℝ) := binEntropy p / log 2

lemma bits_eq (p : ℝ) :
    bits p = p * logb 2 (1 / p) + (1 - p) * logb 2 (1 / (1 - p)) := by
  simp only [bits, binEntropy, one_div, logb]
  ring

@[simp] lemma bits_zero : bits 0 = 0 := by simp [bits]
@[simp] lemma bits_one : bits 1 = 0 := by simp [bits]

lemma bits_pos {p : ℝ} (h : 0 < p) (h' : p < 1) : 0 < bits p :=
  div_pos (binEntropy_pos h h') (log_pos (by norm_num))

lemma bits_nonneg {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) : 0 ≤ bits p :=
  div_nonneg (binEntropy_nonneg h h') (log_pos (by norm_num)).le

lemma bits_flip (p : ℝ) : bits (1 - p) = bits p := by simp [bits]
end
end Arche.Lessons.Astra.ProbEntropyChanceAndNets2.Shared
