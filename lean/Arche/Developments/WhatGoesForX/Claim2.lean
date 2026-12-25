import Arche.Lessons.First.W6Polynomials.Fibonacci
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatGoesForX.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.free.universal.what-goes-for-x`, stated in the section "A letter that stands for nothing".
Rings have a `1` and need not be commutative.
-/

open Polynomial

/-- The claim `m2`. -/
theorem certificate :
    (∃ q : ℤ[X], X ^ 10 = q * (X ^ 2 - X - 1) + 55 * X + 34) ∧
    (∀ x : ZMod 2, x ^ 2 = x) ∧ (X ^ 2 : (ZMod 2)[X]) ≠ X := by
  refine ⟨⟨Arche.Lessons.First.W6Polynomials.Fibonacci.q 10, ?_⟩, by decide, fun h => ?_⟩
  · have h := Arche.Lessons.First.W6Polynomials.Fibonacci.power 10 (by decide)
    rw [show Nat.fib 10 = 55 by decide, show Nat.fib (10 - 1) = 34 by decide] at h
    simp only [Nat.cast_ofNat, map_ofNat] at h
    linear_combination h
  · have := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) h
    simp [coeff_X_pow] at this

end Arche.Developments.WhatGoesForX.Claim2
