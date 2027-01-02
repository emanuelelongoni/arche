import Arche.Lessons.Next.N1Cancel.Rectangular

set_option autoImplicit false

namespace Arche.Developments.AHundredRows.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.cancel.rectangular.a-hundred-rows`, stated in the
section "Two products from two factors", at the atom "Tall times wide, and wide times tall".

The ring of the entries need not be commutative.
-/

open Matrix

/-- The claim `m3`. An inverse is one on both sides. -/
theorem certificate (R : Type*) [Ring R] (m n : ℕ) (u : Matrix (Fin m) (Fin n) R)
    (v : Matrix (Fin n) (Fin m) R) :
    (∀ w : Matrix (Fin n) (Fin n) R, (1 - v * u) * w = 1 → w * (1 - v * u) = 1 →
      (1 - u * v) * (1 + u * w * v) = 1 ∧ (1 + u * w * v) * (1 - u * v) = 1) ∧
    (IsUnit (1 - u * v) ↔ IsUnit (1 - v * u)) :=
  Arche.Lessons.Next.N1Cancel.Rectangular.rectangular u v

end Arche.Developments.AHundredRows.Claim3
