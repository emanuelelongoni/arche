import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Creeping
noncomputable section
open Finset

/-- The coefficient at position t+1 is s t, with positions counted from one. -/
theorem certificate (n k : ℕ) (_hk : 1 ≤ k) (s : ℕ → ℝ)
    (h : ∀ j < k, ∑ t ∈ range n, s t * ((t:ℝ)+1)^j = 0)
    (extend : ∀ t < n, s (n+t) = -s t) (j : ℕ) (hj : j ≤ k) :
    ∑ t ∈ range (2*n), s t * ((t:ℝ)+1)^j = 0 := by
  have aux (t : ℕ) (ht : t ∈ range n) :
      s (n+t) * ((↑(n+t):ℝ)+1)^j =
        -(∑ i ∈ range (j+1), (s t * ((t:ℝ)+1)^i) * ((n:ℝ)^(j-i) * j.choose i)) := by
    rw [extend t (mem_range.mp ht), Nat.cast_add,
      show (n:ℝ) + t + 1 = (t:ℝ)+1+n by ring, add_pow, neg_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intros; ring
  rw [two_mul, sum_range_add, sum_congr rfl aux, sum_neg_distrib, sum_comm
    (s := range n) (t := range (j+1)), sum_range_succ]
  have low : (∑ i ∈ range j, ∑ t ∈ range n,
      s t * ((t:ℝ)+1)^i * ((n:ℝ)^(j-i) * j.choose i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [← sum_mul, h i (lt_of_lt_of_le (mem_range.mp hi) hj), zero_mul]
  simp [low]
end
end Arche.Lessons.Astra.ClaimsStraightLine1.Creeping
