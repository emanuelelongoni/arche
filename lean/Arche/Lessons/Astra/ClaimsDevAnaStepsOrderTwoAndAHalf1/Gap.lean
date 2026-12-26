import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Gap

/-- Apply the quadratic exponential bound before taking the nth power,
then keep the two leading terms of the extra factor by Bernoulli. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 500000) :
    Real.exp 1 - (1 + 1 / (n : ℝ)) ^ n > 1 / 470000 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu' : (n : ℝ) ≤ 500000 := by exact_mod_cast hu
  let a := 1 / (2 * (n : ℝ) * (n + 1))
  have ha : 0 < a := by unfold a; positivity
  have step : (1 + 1 / (n : ℝ)) * (1 + a) ≤ Real.exp (1 / n) := by
    refine le_trans (le_of_eq ?_) (Real.quadratic_le_exp_of_nonneg (by positivity))
    unfold a
    field_simp
  have h : (1 + 1 / (n : ℝ)) ^ n * (1 + 1 / (2 * (n + 1 : ℝ))) ≤ Real.exp 1 := by
    rw [show 1 / (2 * (n + 1 : ℝ)) = n * a by unfold a; field_simp]
    refine le_trans (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ a) n)
      (by positivity)) ?_
    rw [← mul_pow]
    refine le_trans (pow_le_pow_left₀ (by positivity) step n) ?_
    rw [← Real.exp_natCast_mul, show (n : ℝ) * (1 / n) = 1 by field_simp]
  have estimate : Real.exp 1 / (2 * (n : ℝ) + 3) ≤ Real.exp 1 - (1 + 1 / (n : ℝ)) ^ n := by
    rw [div_le_iff₀ (by positivity)]
    field_simp at h
    rw [show 1 + 1 / (n : ℝ) = (n + 1 : ℝ) / n by field_simp]
    linarith
  apply lt_of_lt_of_le _ estimate
  rw [lt_div_iff₀ (by positivity)]
  linarith [Real.exp_one_gt_d9]

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Gap
