import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoIslands.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.spec.pieces.two-islands`, stated in the section "Would
squaring have been enough?".
-/

open Polynomial

/-- The integer polynomials modulo `(X² - X)²`. -/
abbrev Ring : Type := ℤ[X] ⧸ Ideal.span {((X : ℤ[X]) ^ 2 - X) ^ 2}

/-- The class of `X`. -/
noncomputable abbrev x : Ring := Ideal.Quotient.mk _ X

/-- The claim `m2`. -/
theorem certificate :
    (∀ k : ℕ, 1 ≤ k → (x ^ k) ^ 2 ≠ x ^ k) ∧
      (3 * x ^ 2 - 2 * x ^ 3) ^ 2 = 3 * x ^ 2 - 2 * x ^ 3 := by
  constructor
  · intro k hk h
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    obtain ⟨g, hg⟩ := h
    -- the derivative at the double zero `1` is `0`, but that of `X ^ (2k) - X ^ k` is `k`
    have := congrArg (fun f : ℤ[X] => (derivative f).eval 1) hg
    simp [derivative_mul, derivative_pow] at this
    omega
  · have h : (x ^ 2 - x) ^ 2 = 0 := by
      rw [← map_pow, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    linear_combination (4 * x ^ 2 - 4 * x - 3) * h

end Arche.Developments.TwoIslands.Claim2
