import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Normal
open Real MeasureTheory ProbabilityTheory Set

private def p (x : ℝ) := ∑ m ∈ Finset.range 12, (-x^2/2)^m / (m.factorial : ℝ)
private def q (c : ℝ) := ∑ m ∈ Finset.range 12,
  ((-1/2 : ℝ)^m * ((c^(2*m+1) - (-c)^(2*m+1)) / ((2*m : ℕ) + 1 : ℝ))) / m.factorial

private lemma error {x : ℝ} (h : |x| ≤ 2) :
    |exp (-x^2/2) - p x| ≤ 1/50000 := by
  let t := -x^2/2
  have ht : |t| ≤ 2 := by
    unfold t
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_abs x, abs_nonneg x]
  have he : |exp t - ∑ m ∈ Finset.range 12, t ^ m / (m.factorial : ℝ)| ≤
      |t| ^ 12 / (Nat.factorial 12 : ℝ) * 2 := by
    have hh := Complex.exp_bound' (x := (t:ℂ)) (n := 12) (by
      rw [Complex.norm_real,Real.norm_eq_abs]
      norm_num
      linarith)
    simpa only [← Complex.ofReal_exp,← Complex.ofReal_pow,← Complex.ofReal_natCast,
      ← Complex.ofReal_div,← Complex.ofReal_sum,← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hh
  refine he.trans (le_trans (b := (2:ℝ)^12 / (Nat.factorial 12 : ℝ) * 2) ?_ ?_)
  · gcongr
  · norm_num [Nat.factorial]

private lemma area (c : ℝ) : (∫ x in -c..c, p x) = q c := by
  unfold p q
  rw [intervalIntegral.integral_finsetSum (fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  apply Finset.sum_congr rfl
  intro m _
  have e (x : ℝ) : (-x^2/2)^m = (-1/2 : ℝ)^m * x^(2*m) := by
    rw [pow_mul,← mul_pow]; congr 1; ring
  simp_rw [e,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]

private lemma approx (c : ℝ) (hc : 0 < c) (h2 : c ≤ 2) :
    |(∫ x in -c..c, exp (-x^2/2)) - q c| ≤ 1/10000 := by
  have i : IntervalIntegrable (fun x : ℝ => exp (-x^2/2)) volume (-c) c :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have j : IntervalIntegrable p volume (-c) c :=
    Continuous.intervalIntegrable (by unfold p; fun_prop) _ _
  rw [← area,← intervalIntegral.integral_sub i j,← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -c) (b := c) (f := fun x => exp (-x^2/2) - p x) (C := 1/50000) (by
      intro x hx
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le (by linarith)] at hx
      exact error (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  apply h.trans
  rw [abs_of_pos (by linarith : 0 < c - -c)]
  linarith

private lemma density (c : ℝ) :
    (∫ x in -c..c, gaussianPDFReal 0 1 x) =
      (√(2 * π))⁻¹ * ∫ x in -c..c, exp (-x^2/2) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1500000 in
theorem endpoints : (∫ x in (-1.955 : ℝ)..1.955, gaussianPDFReal 0 1 x) < 19/20 ∧
    19/20 < (∫ x in (-1.965 : ℝ)..1.965, gaussianPDFReal 0 1 x) := by
  have hp : 0 < √(2 * π) := by positivity
  rw [density,density,inv_mul_lt_iff₀ hp,lt_inv_mul_iff₀ hp]
  constructor
  · have u : q 1.955 < 2.380 := by norm_num [q, Finset.sum_range_succ, Nat.factorial]
    have s : 2.506 < √(2 * π) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [pi_gt_d20]
    linarith [(abs_le.mp (approx 1.955 (by norm_num) (by norm_num))).2]
  · have v : 2.3827 < q 1.965 := by norm_num [q, Finset.sum_range_succ, Nat.factorial]
    have s : √(2 * π) < 2.507 := by
      rw [Real.sqrt_lt (by positivity) (by norm_num)]
      linarith [pi_lt_d20]
    linarith [(abs_le.mp (approx 1.965 (by norm_num) (by norm_num))).1]

set_option maxHeartbeats 1500000 in
theorem printed : 0.949 < (∫ x in (-1.96 : ℝ)..1.96, gaussianPDFReal 0 1 x) ∧
    (∫ x in (-1.96 : ℝ)..1.96, gaussianPDFReal 0 1 x) < 0.951 := by
  have hp : 0 < √(2 * π) := by positivity
  rw [density,lt_inv_mul_iff₀ hp,inv_mul_lt_iff₀ hp]
  have hq : 2.380 < q 1.96 ∧ q 1.96 < 2.382 := by
    norm_num [q, Finset.sum_range_succ, Nat.factorial]
  have err := abs_le.mp (approx 1.96 (by norm_num) (by norm_num))
  constructor
  · have s : √(2 * π) < 2.507 := by
      rw [Real.sqrt_lt (by positivity) (by norm_num)]
      linarith [pi_lt_d20]
    linarith [hq.1,err.1]
  · have s : 2.506 < √(2 * π) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [pi_gt_d20]
    linarith [hq.2,err.2]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Normal

