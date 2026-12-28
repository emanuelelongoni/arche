import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Opening
open Real Filter Topology
noncomputable section

def product (a b : ℝ) :=
  (1 - sigmoid (a+b)) * (1 - sigmoid (a+2*b)) * sigmoid (a+3*b) * sigmoid (a+4*b)

def centered (b : ℝ) := product (-5*b/2) b

lemma factors (b : ℝ) : centered b = (sigmoid (b/2) * sigmoid (3*b/2))^2 := by
  rw [centered, product, ← sigmoid_neg, ← sigmoid_neg]
  ring_nf

lemma below (a b : ℝ) : product a b < 1 := by
  rw [product, ← sigmoid_neg, ← sigmoid_neg]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (by simp only [sigmoid_def]; positivity) (sigmoid_le_one _))
  apply lt_of_le_of_lt (mul_le_of_le_one_right (by simp only [sigmoid_def]; positivity) (sigmoid_le_one _))
  exact lt_of_le_of_lt (mul_le_of_le_one_right (sigmoid_nonneg _) (sigmoid_le_one _)) (sigmoid_lt_one _)

lemma increasing : StrictMono centered := by
  intro a b h
  rw [factors,factors]
  have x : sigmoid (a/2) < sigmoid (b/2) := sigmoid_lt (by linarith)
  have y : sigmoid (3*a/2) < sigmoid (3*b/2) := sigmoid_lt (by linarith)
  exact pow_lt_pow_left₀ ((mul_lt_mul_of_pos_right x (sigmoid_pos _)).trans
    (mul_lt_mul_of_pos_left y (sigmoid_pos _)))
    (mul_nonneg (sigmoid_nonneg _) (sigmoid_nonneg _)) (by decide)

lemma limit : Tendsto centered atTop (𝓝 1) := by
  have hx : Tendsto (fun b : ℝ => b/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hy : Tendsto (fun b : ℝ => 3*b/2) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3)).atTop_div_const (by norm_num)
  simpa [Function.comp_def, funext factors] using
    ((tendsto_sigmoid_atTop.comp hx).mul (tendsto_sigmoid_atTop.comp hy)).pow 2

private def estimate (x : ℝ) := ((1 + x⁻¹)⁻¹ * (1 + (x^3)⁻¹)⁻¹)^2

private lemma exact_estimate (b : ℝ) : centered b = estimate (exp (b/2)) := by
  rw [factors,estimate, sigmoid_def, sigmoid_def, exp_neg, exp_neg, ← exp_natCast_mul]
  norm_num
  ring_nf

private lemma ordered {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : estimate x ≤ estimate y := by
  have hy := hx.trans_le h
  rw [← exp_log hx,← exp_log hy]
  have eq (t : ℝ) : estimate (exp t) = centered (2*t) := by
    rw [exact_estimate,mul_div_cancel_left₀ _ (by norm_num)]
  rw [eq,eq]
  exact increasing.monotone (mul_le_mul_of_nonneg_left (Real.log_le_log hx h) (by norm_num))

private lemma exp_five : 148 < exp 5 ∧ exp 5 < 149 := by
  have eq : exp 5 = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
  rw [eq]
  exact ⟨lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5),
    lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5) (by norm_num)⟩

theorem certificate :
    (∀ a b : ℝ, product a b < 1) ∧ StrictMono centered ∧
    Tendsto centered atTop (𝓝 1) ∧
    (0.85 < centered 5 ∧ centered 5 < 0.86) ∧
    (0.98 < centered 10 ∧ centered 10 < 0.99) ∧
    (∀ a b : ℝ, ∃ t > b, product a b < centered t) := by
  have sq5 : exp (5/2) ^ 2 = exp 5 := by rw [← exp_natCast_mul]; norm_num
  have lo : 12 ≤ exp (5/2) := by nlinarith [exp_five.1,exp_pos (5/2)]
  have hi : exp (5/2) ≤ 12.5 := by nlinarith [exp_five.2]
  refine ⟨below,increasing,limit,?_,?_,?_⟩
  · rw [exact_estimate]
    exact ⟨lt_of_lt_of_le (by norm_num [estimate]) (ordered (by norm_num) lo),
      lt_of_le_of_lt (ordered (exp_pos _) hi) (by norm_num [estimate])⟩
  · rw [exact_estimate,show (10:ℝ)/2 = 5 by norm_num]
    exact ⟨lt_of_lt_of_le (by norm_num [estimate]) (ordered (by norm_num) exp_five.1.le),
      lt_of_le_of_lt (ordered (exp_pos _) exp_five.2.le) (by norm_num [estimate])⟩
  · intro a b
    exact ((eventually_gt_atTop b).and (limit.eventually (lt_mem_nhds (below a b)))).exists

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Opening
