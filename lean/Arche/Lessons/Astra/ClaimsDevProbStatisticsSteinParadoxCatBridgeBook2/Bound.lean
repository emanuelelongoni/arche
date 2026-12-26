import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Bound

theorem bound (U : ℝ → ℝ) (base : U 0 = 1) (pos : ∀ t, 0 < U t)
    (step : ∀ t s : ℝ, 0 < t →
      Real.exp ((t^2-s^2)/2) * (t * U t - (t-s)*(1-U t)) ≤ t * U s) :
    U 3 < 0.18 := by
  have iterate (t s : ℝ) (ht : 0 < t) (hx : 0 ≤ (t^2-s^2)/2) :
      let x := (t^2-s^2)/2
      (1 + x + x^2/2 + x^3/6) * (t * U t - (t-s)*(1-U t)) ≤ t * U s := by
    let x := (t^2-s^2)/2
    have he : 1 + x + x^2/2 + x^3/6 ≤ Real.exp x := by
      simpa [Finset.sum_range_succ, Nat.factorial, x] using Real.sum_le_exp_of_nonneg hx 4
    rcases le_total 0 (t * U t - (t-s)*(1-U t)) with h|h
    · exact (mul_le_mul_of_nonneg_right he h).trans (step t s ht)
    · have hp : 0 ≤ 1 + x + x^2/2 + x^3/6 := by
        have : 0 ≤ x := hx
        positivity
      exact (mul_nonpos_of_nonneg_of_nonpos hp h).trans
        (mul_pos ht (pos s)).le
  linarith only [base,
    iterate (1/3) 0 (by norm_num) (by norm_num),
    iterate (2/3) (1/3) (by norm_num) (by norm_num),
    iterate 1 (2/3) (by norm_num) (by norm_num),
    iterate (4/3) 1 (by norm_num) (by norm_num),
    iterate (5/3) (4/3) (by norm_num) (by norm_num),
    iterate 2 (5/3) (by norm_num) (by norm_num),
    iterate (7/3) 2 (by norm_num) (by norm_num),
    iterate (8/3) (7/3) (by norm_num) (by norm_num),
    iterate 3 (8/3) (by norm_num) (by norm_num)]

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Bound
