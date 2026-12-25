import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.SameStep.Claim6

/-!
Certificate for the claim `m6` of `dev.set.numbers.laws.same-step`, stated in the problem "The only
exception". The proofs are those of the solution.
-/

/-- Part 1: compare the products with `(n + 1) ^ n`. -/
theorem next_power {n : ℕ} (hn : 3 ≤ n) : (n + 1) ^ n < n ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 2) ^ (n + 1) * (n + 1) ^ n < (n + 1) ^ (n + 2) * (n + 1) ^ n :=
      calc (n + 2) ^ (n + 1) * (n + 1) ^ n < (n + 2) ^ (n + 1) * n ^ (n + 1) :=
            Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = (n * (n + 2)) ^ (n + 1) := by rw [mul_comm, mul_pow]
        _ < ((n + 1) ^ 2) ^ (n + 1) := Nat.pow_lt_pow_left (by nlinarith) (by omega)
        _ = (n + 1) ^ (n + 2) * (n + 1) ^ n := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)

/-- The step of part 2: compare the `n`-th powers. -/
theorem step {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) (h : n ^ m < m ^ n)
    (h' : (n + 1) ^ n < n ^ (n + 1)) : (n + 1) ^ m < m ^ (n + 1) := by
  refine lt_of_pow_lt_pow_left₀ n (Nat.zero_le _) ?_
  calc ((n + 1) ^ m) ^ n = ((n + 1) ^ n) ^ m := pow_right_comm _ _ _
    _ < (n ^ (n + 1)) ^ m := Nat.pow_lt_pow_left h' (by omega)
    _ = (n ^ m) ^ (n + 1) := pow_right_comm _ _ _
    _ < (m ^ n) ^ (n + 1) := Nat.pow_lt_pow_left h (by omega)
    _ = (m ^ (n + 1)) ^ n := pow_right_comm _ _ _

/-- Part 2. -/
theorem larger {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n) : n ^ m < m ^ n := by
  induction n, hmn using Nat.le_induction with
  | base => exact next_power hm
  | succ n hn ih =>
    have h3 : 3 ≤ n := by omega
    exact step (by omega) h3 ih (next_power h3)

/-- Part 3, the case `m = 2`. -/
theorem two_pow {n : ℕ} (hn : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => exact step le_rfl (by omega) ih (next_power (by omega))

/-- Part 3: `2`, `4` is the only exception. -/
theorem only {m n : ℕ} (hmn : m < n) : m ^ n = n ^ m ↔ m = 2 ∧ n = 4 := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  rcases Nat.lt_or_ge m 3 with hm | hm
  · interval_cases m
    · rw [zero_pow (by omega), pow_zero] at h
      omega
    · rw [one_pow, pow_one] at h
      omega
    · rcases Nat.lt_or_ge n 5 with hn | hn
      · interval_cases n
        · norm_num at h
        · exact ⟨rfl, rfl⟩
      · exact absurd h (two_pow hn).ne'
  · exact absurd h (larger hm hmn).ne'

/-- The claim `m6`. In Lean, too, `0 ^ 0 = 1`. -/
theorem certificate :
    (∀ n : ℕ, 3 ≤ n → n ^ (n + 1) > (n + 1) ^ n) ∧
    (∀ m n : ℕ, 3 ≤ m → m < n → m ^ n > n ^ m) ∧
    (0 : ℕ) ^ 0 = 1 ∧ (∀ m n : ℕ, m < n ∧ m ^ n = n ^ m ↔ m = 2 ∧ n = 4) ∧
    (∀ n : ℕ, 5 ≤ n → 2 ^ n > n ^ 2) ∧
    -- the step from `n` to `n + 1`
    ∀ m n : ℕ, 2 ≤ m → 3 ≤ n → m ^ n > n ^ m → n ^ (n + 1) > (n + 1) ^ n →
      m ^ (n + 1) > (n + 1) ^ m :=
  ⟨fun _ => next_power, fun _ _ => larger, rfl,
    fun _ _ => ⟨fun h => (only h.1).1 h.2, fun h => ⟨by omega, (only (by omega)).2 h⟩⟩,
    fun _ => two_pow, fun _ _ => step⟩

end Arche.Developments.SameStep.Claim6
