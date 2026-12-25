import Arche.Lessons.First.W6Polynomials.Fibonacci
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatGoesForX.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.free.universal.what-goes-for-x`, stated in the opening.
Rings have a `1` and need not be commutative.
-/

/-- If `s² = s + 1`, then each power of `s` from the third on is the sum of the two before it. -/
theorem step {S : Type*} [Ring S] {s : S} (hs : s ^ 2 = s + 1) (n : ℕ) :
    s ^ (n + 2) = s ^ (n + 1) + s ^ n := by
  rw [pow_add, hs, mul_add, mul_one, ← pow_succ]

/-- The claim `m1`. -/
theorem certificate :
    -- the powers of `4` on the clock with eleven hours, which repeat after five steps
    (List.range 6).map (fun n => (4 : ZMod 11) ^ n) = [1, 4, 5, 9, 3, 1] ∧
    (∀ n : ℕ, (4 : ZMod 11) ^ (n + 5) = 4 ^ n) ∧
    -- in every ring the equation gives all the others, and the tenth power
    (∀ (S : Type*) [Ring S] (s : S), s ^ 2 = s + 1 →
      (∀ n : ℕ, s ^ (n + 2) = s ^ (n + 1) + s ^ n) ∧ s ^ 10 = 55 * s + 34) ∧
    -- two elements that satisfy the equation
    ((1 + √5) / 2 : ℝ) ^ 2 = (1 + √5) / 2 + 1 ∧ (4 : ZMod 11) ^ 2 = 4 + 1 ∧
    -- for the numbers `2` and `3` the rule fails at every `n`
    ∀ n : ℕ, (2 : ℤ) ^ (n + 2) ≠ 2 ^ (n + 1) + 2 ^ n ∧ (3 : ℤ) ^ (n + 2) ≠ 3 ^ (n + 1) + 3 ^ n := by
  refine ⟨by decide, fun n => ?_, fun S _ s hs => ⟨step hs, ?_⟩,
    Arche.Lessons.First.W6Polynomials.Fibonacci.α_sq, by decide, fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [pow_add, show (4 : ZMod 11) ^ 5 = 1 by decide, mul_one]
  · have h := Arche.Lessons.First.W6Polynomials.Fibonacci.everywhere s hs 10 (by decide)
    rw [show Nat.fib 10 = 55 by decide, show Nat.fib (10 - 1) = 34 by decide] at h
    exact_mod_cast h
  · have := pow_pos (show (0 : ℤ) < 2 by decide) n
    rw [pow_add, pow_succ] at h
    omega
  · have := pow_pos (show (0 : ℤ) < 3 by decide) n
    rw [pow_add, pow_succ] at h
    omega

end Arche.Developments.WhatGoesForX.Claim1
