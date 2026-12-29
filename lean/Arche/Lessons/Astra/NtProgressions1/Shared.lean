import Mathlib

namespace Arche.Lessons.Astra.NtProgressions1.Shared

open Finset

/-- Summation by parts with nonnegative decreasing weights. All
coefficients of the partial sums have the same sign and telescope. -/
lemma weighted {a : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (ha : ∀ k ≤ n, ‖∑ i ∈ range k, a i‖ ≤ B)
    (hw : Antitone w) (hn : 0 ≤ w (n-1)) :
    ‖∑ i ∈ range n, w i • a i‖ ≤ B * w 0 := by
  rw [sum_range_by_parts]
  apply le_trans (norm_sub_le _ _)
  rw [norm_smul,Real.norm_of_nonneg hn]
  have e : ∑ i ∈ range (n-1), (w i - w (i+1)) * B = (w 0 - w (n-1)) * B := by
    rw [← sum_mul,sum_range_sub']
  apply le_trans (b := w (n-1)*B + ∑ i ∈ range (n-1), (w i - w (i+1)) * B)
  · refine add_le_add (mul_le_mul_of_nonneg_left (ha n le_rfl) hn)
      ((norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_))
    rw [mem_range] at hi
    have h := hw (Nat.le_succ i)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact mul_le_mul_of_nonneg_left (ha (i+1) (by omega)) (sub_nonneg.mpr h)
  rw [e]
  exact le_of_eq (by ring)

end Arche.Lessons.Astra.NtProgressions1.Shared
