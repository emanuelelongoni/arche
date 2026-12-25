import Mathlib.Algebra.Ring.Defs

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim9

/-!
Certificate for the claim `m9` of `dev.ring.free.monoid.instead-of-exponents`, stated in the last sentence of "What to take with you".
-/

/-- The claim `m9`. If moreover `v` is not `0`, then `x` and `x + v` are different. -/
theorem certificate (R : Type*) [Ring R] (u v : R) (h : u * v = 0) :
    (∀ x : R, u * x = u * (x + v)) ∧ (v ≠ 0 → ∀ x : R, x ≠ x + v) :=
  ⟨fun x => by rw [mul_add, h, add_zero], fun hv x hx => hv (add_left_cancel (hx.symm.trans (add_zero x).symm))⟩

end Arche.Developments.InsteadOfExponents.Claim9
