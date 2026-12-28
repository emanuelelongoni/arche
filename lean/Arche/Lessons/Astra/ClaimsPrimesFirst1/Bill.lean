import Mathlib

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Bill
open Finset Real

/-- As in ArithmeticFunctions.Mertens, expand the factorial over its prime support. -/
lemma expansion (n : ℕ) :
    log n.factorial = ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * log p := by
  have he : n.factorial.primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    by_cases h : p.Prime
    · simp [h, h.dvd_factorial, Nat.factorial_ne_zero]
    · simp [h]
  have h := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  rw [he] at h
  conv_lhs => rw [h, Nat.cast_prod]
  rw [log_prod]
  · simp only [Nat.cast_pow, log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity

lemma increment {t : ℝ} (ht : 0 < t) : log (t+1) - log t ≤ 1/t := by
  rw [← log_div (by positivity) ht.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

/-- Keep the constant 1 in order to handle the real interval up to n+1. -/
lemma size (n : ℕ) (hn : 1 ≤ n) :
    n * log n - n + 1 ≤ log n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h := (le_div_iff₀ (show (0:ℝ) < n by positivity)).mp (increment (t := n) (by positivity))
    have hf := Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    push_cast
    linarith

lemma paid (n : ℕ) (hn : 1 ≤ n) :
    log n - 1 + 1/n ≤ ∑ p ∈ Nat.primesLE n, log p / ((p:ℝ)-1) := by
  have pos : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add, mul_one_div_cancel pos.ne', mul_sub, mul_one]
  apply (size n hn).trans
  rw [expansion, mul_sum]
  apply sum_le_sum
  intro p hp
  have h := Nat.prime_of_mem_primesLE hp
  have hp' : (1:ℝ) < p := by exact_mod_cast h.one_lt
  have hv : (n.factorial.factorization p : ℝ) ≤ (n:ℝ)/(p-1) := by
    have hd : (n.factorial.factorization p : ℝ) ≤ ↑(n/(p-1)) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred h n
    have ht := hd.trans Nat.cast_div_le
    rwa [Nat.cast_sub h.one_lt.le, Nat.cast_one] at ht
  apply (mul_le_mul_of_nonneg_right hv (log_nonneg hp'.le)).trans
  exact le_of_eq (by ring)

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    log n - 1 < ∑ p ∈ Nat.primesLE n, log p / ((p:ℝ)-1) :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (paid n hn)

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Bill
