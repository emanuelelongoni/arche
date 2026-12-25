import Arche.Lessons.QuadraticForms.Shared

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim3

open Arche.Lessons.QuadraticForms.Shared

/-!
Certificate for the claim `m3` of `dev.nt.quadratic.formulas.every-second-number`, stated in the
section "A sign for each pair".

A place `v` is a prime or infinity, and `v.Completion` is the field of the p-adic numbers or of the
real numbers. The symbol is `hilb a b`, a sign. The first two parts of the certificate say what it is.
-/

/-- The claim `m3`. -/
theorem certificate :
    (∀ (v : Place) (a b : v.Completion), a ≠ 0 → b ≠ 0 →
      -- the definition of the symbol
      (hilb a b = 1 ↔ ∃ x y z : v.Completion, (x, y, z) ≠ (0, 0, 0) ∧
        z ^ 2 = a * x ^ 2 + b * y ^ 2) ∧
      (hilb a b = -1 ↔ ¬ ∃ x y z : v.Completion, (x, y, z) ≠ (0, 0, 0) ∧
        z ^ 2 = a * x ^ 2 + b * y ^ 2) ∧
      -- the order does not matter
      hilb a b = hilb b a ∧
      -- squares other than zero may be multiplied to `a` or to `b`
      (∀ c : v.Completion, c ≠ 0 → hilb (a * c ^ 2) b = hilb a b ∧ hilb a (b * c ^ 2) = hilb a b) ∧
      -- squares have the symbol 1
      (IsSquare a ∨ IsSquare b → hilb a b = 1) ∧
      hilb a (-a) = 1) ∧
    -- the completion at infinity is the field of the real numbers, and there only signs matter
    Place.infinite.Completion = ℝ ∧
    (∀ a b : ℝ, hilb a b = -1 ↔ a < 0 ∧ b < 0) :=
  ⟨fun _ a b _ _ => ⟨hilb_one, hilb_neg, swap a b,
    fun _ hc => ⟨sqLeft a b hc, sqRight a b hc⟩,
    fun h => h.elim (ofSquareLeft b) (ofSquare a), negSelf a⟩, rfl, real⟩

end Arche.Developments.EverySecondNumber.Claim3
