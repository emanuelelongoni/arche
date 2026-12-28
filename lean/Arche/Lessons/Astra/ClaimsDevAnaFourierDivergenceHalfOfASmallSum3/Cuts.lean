import Arche.Lessons.FourierPointwise.FejerPolynomials
import Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum3.Large

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum3.Cuts
open Arche.Lessons.FourierPointwise.Shared Arche.Lessons.FourierPointwise.FejerPolynomials
open scoped Real

/-- Only pairs separated by the cut contribute at zero. -/
theorem cuts (n : ℕ) :
    (∀ N : ℕ, ∃ r : ℝ, S (Q n) N 0 = r ∧ 0 ≤ r ∧ r ≤ H n) ∧
    S (Q n) (2*n-1) 0 = H n ∧ S (Q n) (2*n) 0 = H n := by
  refine ⟨?_, ?_, S_middle n⟩
  · intro N
    let term := fun k : ℕ =>
      if 2*n-(k+1) ≤ N ∧ N < 2*n+(k+1) then 1 / ((k:ℝ)+1) else 0
    refine ⟨∑ k ∈ Finset.range n, term k, ?_, ?_, ?_⟩
    · rw [S_Q, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k _
      unfold term
      split_ifs <;> first | omega | simp
    · apply Finset.sum_nonneg
      intro k _
      unfold term
      split <;> positivity
    · apply Finset.sum_le_sum
      intro k _
      unfold term
      split
      · exact le_rfl
      · positivity
  · rw [S_Q, H]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    ring

set_option maxRecDepth 8192 in
theorem certificate :
    (∀ n : ℕ, (∀ N : ℕ, ∃ r : ℝ, S (Q n) N 0 = r ∧ 0 ≤ r ∧ r ≤ H n) ∧
      S (Q n) (2*n-1) 0 = H n ∧ S (Q n) (2*n) 0 = H n) ∧
    2 * π < H 400 := by
  refine ⟨cuts, ?_⟩
  unfold H
  exact Large.large

end Arche.Lessons.Astra.ClaimsDevAnaFourierDivergenceHalfOfASmallSum3.Cuts
