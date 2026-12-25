import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.free.monoid.instead-of-exponents`, stated in the section "What an exponent must be able to do".
The variables `X` and `Y` are `X 0` and `X 1` in `MvPolynomial (Fin 2) ℤ`.
-/

open MvPolynomial

/-- The claim `m2`. -/
theorem certificate :
    (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℤ) ^ 2 =
      1 + 2 * X 0 + 2 * X 1 + X 0 ^ 2 + 2 * (X 0 * X 1) + X 1 ^ 2 ∧
    ¬ ∃ e : ℤ, Even e ∧ ∀ m : ℤ, Even m → e * m = m ∧ m * e = m := by
  refine ⟨by ring, ?_⟩
  rintro ⟨e, ⟨k, rfl⟩, h⟩
  have := (h 2 even_two).1
  omega

end Arche.Developments.InsteadOfExponents.Claim2
