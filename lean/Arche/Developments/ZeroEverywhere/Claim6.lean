import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ZeroEverywhere.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.spec.radical.zero-everywhere`, stated in the pause after the
first problem.
-/

/-- The claim `m6`. -/
theorem certificate {R : Type*} [CommRing R] (x y : R) (n : ℕ) (_ : 1 ≤ n) (hx : x ^ n = 0)
    (hy : y ^ n = 0) (a b : R) : (a * x + b * y) ^ (2 * n - 1) = 0 := by
  rw [two_mul]
  exact (Commute.all _ _).add_pow_add_eq_zero_of_pow_eq_zero
    (by rw [mul_pow, hx, mul_zero]) (by rw [mul_pow, hy, mul_zero])

end Arche.Developments.ZeroEverywhere.Claim6
