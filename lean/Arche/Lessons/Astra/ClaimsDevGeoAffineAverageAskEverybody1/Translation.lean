import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Translation

noncomputable def c (n : ℕ) (k : ℤ) : ℝ := if 1 ≤ k ∧ k ≤ n then 1/n else 0

theorem certificate :
    (∀ x : ℝ, x + 1 ≠ x) ∧
    ∀ n : ℕ, 1 ≤ n → ∑' k : ℤ, |c n k - c n (k-1)| = 2/(n : ℝ) := by
  refine ⟨by simp, ?_⟩
  intro n hn
  have h : (1 : ℤ) ≠ n + 1 := by omega
  rw [tsum_eq_sum (s := {1, (n : ℤ)+1})]
  · rw [Finset.sum_pair h]
    simp [c, show (1 : ℤ) ≤ n by omega, abs_of_nonneg]
    ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have e : (1 ≤ k ∧ k ≤ n) ↔ (1 ≤ k-1 ∧ k-1 ≤ n) := by omega
    simp [c, e]

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Translation
