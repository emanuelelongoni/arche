import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum3.Large

open scoped Real

/-- Compare the harmonic sum after its first two terms with log(401/3).
Since 401/3 exceeds 2^7, a lower bound for log 2 suffices. -/
theorem large : 2 * π < ∑ k ∈ Finset.range 400, 1 / ((k : ℝ) + 1) := by
  have lower := Real.strictMono_eulerMascheroniSeq (show 2 < 400 by norm_num)
  have two : (harmonic 2 : ℝ) = 3/2 := by norm_num [harmonic, Finset.sum_range_succ]
  unfold Real.eulerMascheroniSeq at lower
  rw [two] at lower
  have gap := Real.log_lt_log (by positivity : 0 < (3 : ℝ) * 2^7)
    (by norm_num : (3 : ℝ) * 2^7 < 401)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at gap
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num,
    show (400 : ℝ) + 1 = 401 by norm_num] at lower gap
  have h : 2 * π < (harmonic 400 : ℝ) := by
    linarith only [lower, gap, Real.pi_lt_d2, Real.log_two_gt_d9]
  have as_sum (n : ℕ) : (harmonic n : ℝ) = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
    simp [harmonic, one_div]
  rw [← as_sum]
  exact h

end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum3.Large
