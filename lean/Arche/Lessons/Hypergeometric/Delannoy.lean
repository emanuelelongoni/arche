import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.Defs

namespace Arche.Lessons.Hypergeometric.Delannoy
open Finset Defs

/-- The number `D_n`. -/
def D (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose k * (n + k).choose k

/-- Step 1. The certificate; `T n k` is the term, with the value 0 for `k = -1`. -/
theorem difference {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((n : ℚ) + 1) * T (n + 1) k - 3 * (2 * n + 1) * T n k + n * T (n - 1) k =
      2 * (2 * n + 1) * (T n (k - 1) - T n k) := by
  obtain ⟨h1, h2, h3, h4⟩ := common_factor hn k
  have poly : ∀ n k : ℚ, (n + 1) * ((n + k) * (n + k + 1)) - (2 * n + 1) * ((n + k) * (n + 1 - k))
      + n * ((n + 1 - k) * (n - k)) = 2 * (2 * n + 1) * k ^ 2 := by
    intro n k; ring
  rw [h1, h2, h3, h4]
  linear_combination h n k * poly n k

lemma T_zero {n k : ℕ} (hk : n < k) : T n k = 0 := by
  simp [Nat.choose_eq_zero_of_lt hk]

lemma sum_T {n L : ℕ} (hL : n + 1 ≤ L) : ∑ k ∈ range L, T n k = D n := by
  have : (D n : ℚ) = ∑ k ∈ range (n + 1), T n k := by simp [D, T_nat]
  rw [this]; symm
  refine sum_subset (by simpa using hL) fun k _ hk => T_zero ?_
  simp only [mem_range, not_lt] at hk; omega

/-- Step 2. Sum over `0 ≤ k ≤ n+1`. -/
theorem recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℤ) + 1) * D (n + 1) = 3 * (2 * n + 1) * D n - n * D (n - 1) := by
  have right : ∑ k ∈ range (n + 2), 2 * (2 * (n : ℚ) + 1) * (T n ((k : ℕ) - 1) - T n (k : ℕ))
      = 0 := by
    have := sum_range_sub' (fun k : ℕ => T n ((k : ℤ) - 1)) (n + 2)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
    rw [← mul_sum, this]
    have e : ((n : ℤ) + ((2 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, T_zero (Nat.lt_succ_self n), T_neg _ (by simp)]; simp
  rw [← sum_congr rfl fun k _ => difference hn k, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, sum_T (by omega), sum_T (by omega), sum_T (by omega)] at right
  have : ((n : ℤ) + 1) * D (n + 1) - 3 * (2 * n + 1) * D n + n * D (n - 1) = 0 := by
    exact_mod_cast right
  linarith

/-- Vandermonde's identity in the form `C(n+k,k) = ∑ C(n,j) C(k,j)`. -/
lemma expand (n k : ℕ) (hk : k ≤ n) :
    (n + k).choose k = ∑ j ∈ range (n + 1), n.choose j * k.choose j := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (sum_congr rfl fun j hj => ?_).trans
    (sum_subset (range_mono (by omega : k + 1 ≤ n + 1)) fun j _ hj => ?_)
  · rw [Nat.choose_symm (by simpa [Nat.lt_succ_iff] using hj)]
  · rw [Nat.choose_eq_zero_of_lt (by simpa using hj : k < j), mul_zero]

/-- The inner sum: `∑_k C(n,k) C(k,j) = C(n,j) 2^(n-j)`. -/
lemma inner (n j : ℕ) (hj : j ≤ n) :
    ∑ k ∈ range (n + 1), n.choose k * k.choose j = n.choose j * 2 ^ (n - j) := by
  have split : ∑ k ∈ range (n + 1), n.choose k * k.choose j =
      ∑ k ∈ Ico j (n + 1), n.choose k * k.choose j := by
    symm
    refine sum_subset (fun k hk => by simp only [mem_Ico, mem_range] at *; omega) fun k hk hk' => ?_
    rw [Nat.choose_eq_zero_of_lt (n := k) (k := j)
      (by simp only [mem_Ico, mem_range] at *; omega), mul_zero]
  rw [split, sum_Ico_eq_sum_range, ← Nat.sum_range_choose, mul_sum,
    show n + 1 - j = n - j + 1 by omega]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.choose_mul (by omega), Nat.add_sub_cancel_left]

/-- Step 3. Exchange of the two sums, and `j ↦ n - j`. -/
theorem second (n : ℕ) : D n = ∑ k ∈ range (n + 1), n.choose k ^ 2 * 2 ^ k := by
  calc D n = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
        n.choose j * (n.choose k * k.choose j) := by
        refine sum_congr rfl fun k hk => ?_
        rw [expand n k (by simpa [Nat.lt_succ_iff] using hk), mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ range (n + 1), n.choose j ^ 2 * 2 ^ (n - j) := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, inner n j (by simpa [Nat.lt_succ_iff] using hj)]; ring
    _ = _ := by
        rw [← sum_range_reflect]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
        rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hk',
          show n - (n - k) = k by omega]

/-- x.comb.hypergeometric.delannoy.solution, parts (a) and (b). -/
theorem certificate :
    (∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) * D (n + 1) = 3 * (2 * n + 1) * D n - n * D (n - 1)) ∧
    ∀ n : ℕ, D n = ∑ k ∈ range (n + 1), n.choose k ^ 2 * 2 ^ k :=
  ⟨fun _ hn => recurrence hn, second⟩

end Arche.Lessons.Hypergeometric.Delannoy
