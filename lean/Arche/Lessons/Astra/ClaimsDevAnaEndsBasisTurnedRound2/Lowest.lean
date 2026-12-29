import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Lowest

/-- Apply the trace identity from the reading, with unit density. -/
theorem certificate (L : ℕ → ℝ) (a b : ℝ) (G : ℝ → ℝ → ℝ)
    (pos : ∀ n, 0 < L n)
    (trace : HasSum (fun n => 1 / L n) (∫ x in a..b, G x x))
    (diag : (∫ x in a..b, G x x) = 1/10) :
    ∀ n, 10 < L n := by
  intro n
  have h := trace.summable.sum_le_tsum {n,n+1} (fun i _ => (one_div_pos.mpr (pos i)).le)
  rw [trace.tsum_eq,diag,Finset.sum_pair (by omega : n ≠ n+1)] at h
  have v : 1/L n < 1/10 := by linarith [one_div_pos.mpr (pos (n+1))]
  exact (one_div_lt_one_div (pos n) (by norm_num : (0:ℝ)<10)).mp v

end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Lowest

