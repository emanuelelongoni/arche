import Arche.Lessons.First.W6Polynomials.Fibonacci
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatGoesForX.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.free.universal.what-goes-for-x`, stated in the problem "Fibonacci on a clock".
Rings have a `1` and need not be commutative.
-/

open Arche.Lessons.First.W6Polynomials

/-- Two neighbours give the next pair of neighbours, and the pair before can be recovered. -/
def next (A : Type*) [AddCommGroup A] : Equiv.Perm (A × A) where
  toFun p := (p.2, p.2 + p.1)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The pair at `n` comes from the pair `0, 1` in `n` steps. -/
theorem pair_eq (R : Type*) [Ring R] (n : ℕ) :
    ((Nat.fib n : R), (Nat.fib (n + 1) : R)) = (next R ^ n) (0, 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih, Nat.fib_add_two, Nat.cast_add, add_comm (Nat.fib n : R)]
    rfl

/-- In every finite ring the Fibonacci numbers repeat from the beginning. -/
theorem repeats (R : Type*) [Ring R] [Finite R] :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, (Nat.fib (n + k) : R) = Nat.fib n := by
  refine ⟨orderOf (next R), orderOf_pos _, fun n => ?_⟩
  have h := pair_eq R (n + orderOf (next R))
  rw [pow_add, pow_orderOf_eq_one, mul_one, ← pair_eq] at h
  exact congrArg Prod.fst h

/-- In `ℤ/19`: subtract the formulas for the two solutions `15` and `5`. -/
theorem difference (n : ℕ) : (15 : ZMod 19) ^ n - 5 ^ n = 10 * Nat.fib n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Fibonacci.everywhere (15 : ZMod 19) (by decide) n hn,
      Fibonacci.everywhere (5 : ZMod 19) (by decide) n hn]
    ring

/-- The claim `m6`. In (b) the last statement, on `1 - s`, holds in every ring, commutative or not. That `18` is the
smallest period modulo `19` is not part of the certificate. -/
theorem certificate :
    -- (a)
    ((4 : ZMod 11) ^ 2 = 4 + 1 ∧ (8 : ZMod 11) ^ 2 = 8 + 1 ∧
      (∀ n : ℕ, (8 : ZMod 11) ^ n - 4 ^ n = 4 * Nat.fib n) ∧
      ∀ n : ℕ, (Nat.fib (n + 10) : ZMod 11) = Nat.fib n) ∧
    -- (b)
    ((5 : ZMod 19) ^ 2 = 5 + 1 ∧ (15 : ZMod 19) ^ 2 = 15 + 1 ∧
      (∀ n : ℕ, (15 : ZMod 19) ^ n - 5 ^ n = 10 * Nat.fib n) ∧
      (∀ n : ℕ, (Nat.fib (n + 18) : ZMod 19) = Nat.fib n) ∧
      ∀ (S : Type*) [Ring S] (s : S), s ^ 2 = s + 1 → (1 - s) ^ 2 = (1 - s) + 1) ∧
    -- (c)
    (∀ s : ZMod 7, s ^ 2 ≠ s + 1) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, (Nat.fib (n + k) : ZMod m) = Nat.fib n := by
  refine ⟨⟨by decide, by decide, fun n => ?_, fun n => ?_⟩,
    ⟨by decide, by decide, difference, fun n => ?_, fun S _ s hs => ?_⟩, by decide, fun m hm => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Fibonacci.residues n hn
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · exact Fibonacci.period n hn
  · have h5 : (5 : ZMod 19) ^ 18 = 1 := by
      rw [show 18 = 9 * 2 from rfl, pow_mul, show (5 : ZMod 19) ^ 9 = 1 by decide, one_pow]
    have h15 : (15 : ZMod 19) ^ 18 = 1 := by
      rw [show 18 = 9 * 2 from rfl, pow_mul, show (15 : ZMod 19) ^ 9 = -1 by decide, neg_one_sq]
    have h : (10 : ZMod 19) * Nat.fib (n + 18) = 10 * Nat.fib n := by
      rw [← difference, ← difference, pow_add, pow_add, h5, h15, mul_one, mul_one]
    have h2 : (2 : ZMod 19) * 10 = 1 := by decide
    rw [← one_mul (Nat.fib (n + 18) : ZMod 19), ← h2, mul_assoc, h, ← mul_assoc, h2, one_mul]
  · have e : (1 - s) ^ 2 = 1 - s - s + s ^ 2 := by noncomm_ring
    rw [e, hs]
    abel
  · have : NeZero m := ⟨by omega⟩
    exact repeats (ZMod m)

end Arche.Developments.WhatGoesForX.Claim6
