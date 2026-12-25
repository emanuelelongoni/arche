import Arche.Drills.Items.TwoWitnesses

set_option autoImplicit false

namespace Arche.Developments.TwoWitnesses.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.factoring.degree-patterns.two-witnesses`, stated in the
opening.

The coefficients are taken modulo `p` by the map `ℤ → ZMod p`, and are read as rational numbers by
the map `ℤ → ℚ`.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring

/-- The claim `m1`. -/
theorem certificate :
    ((X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = X * (X ^ 3 + X ^ 2 + 1) ∧
      (X ^ 4 + X ^ 3 + X + 2 : ℤ[X]).map (Int.castRingHom (ZMod 3)) =
        (X ^ 2 + 1) * (X ^ 2 + X + 2)) ∧
    (Irreducible (X : (ZMod 2)[X]) ∧ Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
      Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) ∧ Irreducible (X ^ 2 + X + 2 : (ZMod 3)[X])) ∧
    Irreducible (X ^ 4 + X ^ 3 + X + 2 : ℚ[X]) := by
  refine ⟨⟨Patterns.ex_two, Patterns.ex_three⟩, ⟨irreducible_X, Patterns.cubic_irreducible,
    Patterns.quadratic_irreducible, Patterns.quadratic_irreducible'⟩, ?_⟩
  simpa [Patterns.rat, Patterns.ex] using Patterns.ex_irreducible

end Arche.Developments.TwoWitnesses.Claim1
