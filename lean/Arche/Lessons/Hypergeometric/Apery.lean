import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.Defs

namespace Arche.Lessons.Hypergeometric.Apery
open Finset Defs

/-- Apéry's numbers. -/
def A (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) ^ 2

/-- The term `F(n,k) = C(n,k)² C(n+k,k)²` for integers `k`, with the value 0 for `k < 0`. -/
def F (n : ℕ) (k : ℤ) : ℚ := T n k ^ 2

def B (n : ℕ) (k : ℤ) : ℚ := 4 * (2 * n + 1) * (k * (2 * k + 1) - (2 * n + 1) ^ 2) * F n k

/-- Step 1. The four terms and the square of the common factor `h`. -/
theorem factors {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    F (n + 1) k = ((n + k) * (n + k + 1) * h n k) ^ 2 ∧
    F n k = ((n + k) * (n + 1 - k) * h n k) ^ 2 ∧
    F (n - 1) k = ((n + 1 - k) * (n - k) * h n k) ^ 2 ∧
    F n (k - 1) = (k ^ 2 * h n k) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := common_factor hn k
  exact ⟨by rw [F, h1], by rw [F, h2], by rw [F, h3], by rw [F, h4]⟩

/-- Step 2. The combination of three terms is a difference. -/
theorem difference {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((n : ℚ) + 1) ^ 3 * F (n + 1) k - (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * F n k
      + n ^ 3 * F (n - 1) k = B n k - B n (k - 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := factors hn k
  -- the identity of polynomials
  have poly : ∀ n k : ℚ, (n + 1) ^ 3 * (n + k) ^ 2 * (n + k + 1) ^ 2
      - (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * (n + k) ^ 2 * (n + 1 - k) ^ 2
      + n ^ 3 * (n + 1 - k) ^ 2 * (n - k) ^ 2
      = 4 * (2 * n + 1) * ((k * (2 * k + 1) - (2 * n + 1) ^ 2) * (n + k) ^ 2 * (n + 1 - k) ^ 2
        - ((k - 1) * (2 * k - 1) - (2 * n + 1) ^ 2) * k ^ 4) := by
    intro n k; ring
  rw [B, B, h1, h2, h3, h4]
  push_cast
  linear_combination h n k ^ 2 * poly n k

lemma F_zero {n k : ℕ} (hk : n < k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt hk]

lemma sum_F {n L : ℕ} (hL : n + 1 ≤ L) : ∑ k ∈ range L, F n k = A n := by
  have : (A n : ℚ) = ∑ k ∈ range (n + 1), F n k := by
    simp only [A, F, T_nat]; push_cast
    exact sum_congr rfl fun k _ => by ring
  rw [this]; symm
  refine sum_subset (by simpa using hL) fun k _ hk => F_zero ?_
  simp only [mem_range, not_lt] at hk; omega

/-- Step 3. Sum over `0 ≤ k ≤ n+1`. -/
theorem recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℤ) + 1) ^ 3 * A (n + 1) - (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * A n
      + n ^ 3 * A (n - 1) = 0 := by
  have right : ∑ k ∈ range (n + 2), (B n (k : ℕ) - B n ((k : ℕ) - 1)) = 0 := by
    have := sum_range_sub (fun k : ℕ => B n ((k : ℤ) - 1)) (n + 2)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at this
    rw [this]
    have e : ((n : ℤ) + ((2 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, B, F_zero (Nat.lt_succ_self n), B, F, T_neg _ (by simp)]; simp
  rw [← sum_congr rfl fun k _ => difference hn k, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, sum_F (by omega), sum_F (by omega), sum_F (by omega)] at right
  exact_mod_cast right

/-- comb.hypergeometric.apery.proof: the initial values, the recurrence, and the next two values. -/
theorem certificate :
    A 0 = 1 ∧ A 1 = 5 ∧
    (∀ n : ℕ, 1 ≤ n → ((n : ℤ) + 1) ^ 3 * A (n + 1)
      - (34 * n ^ 3 + 51 * n ^ 2 + 27 * n + 5) * A n + n ^ 3 * A (n - 1) = 0) ∧
    A 2 = 73 ∧ A 3 = 1445 :=
  ⟨by decide, by decide, fun _ hn => recurrence hn, by decide, by decide⟩

end Arche.Lessons.Hypergeometric.Apery
