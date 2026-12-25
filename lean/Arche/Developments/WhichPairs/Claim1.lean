import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim1

open Polynomial

/-!
Certificate for the claim `m1` of `dev.ring.factoring.quartic.which-pairs`, stated in
the opening.
-/

/-- The claim `m1`. The factorisation holds over every commutative ring, so over the integers, the
rational and the real numbers. For real `x` the value `x ^ 4 + 4` is at least `4`, so it is not `0`,
and the polynomial has no real root. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R],
      (X ^ 4 + 4 : R[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) ∧
      ((X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) : R[X]) = (X ^ 2 + 2) ^ 2 - (2 * X) ^ 2) ∧
    (∀ x : ℝ, 4 ≤ x ^ 4 + 4 ∧ x ^ 4 + 4 ≠ 0) ∧
    ∀ x : ℝ, ¬ (X ^ 4 + 4 : ℝ[X]).IsRoot x := by
  have h : ∀ x : ℝ, 4 ≤ x ^ 4 + 4 := fun x => by nlinarith [sq_nonneg (x ^ 2)]
  refine ⟨fun R _ => ⟨by ring, by ring⟩, fun x => ⟨h x, ne_of_gt (by linarith [h x])⟩, fun x hx => ?_⟩
  have h1 : x ^ 4 + 4 = 0 := by simpa [IsRoot] using hx
  linarith [h x]

end Arche.Developments.WhichPairs.Claim1
