import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check07

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-07`.

The system `x + y = 1`, `y + z = 1`, `z + w = 1`, `w + x = 0` over the rational numbers. If the first
equation is taken once and the others `p`, `q`, `r` times, the left sides add up to `0` for all values
of the unknowns exactly for `(p, q, r) = (-1, 1, -1)`. Then the right sides add up to `1`, so the
system has no solution.
-/

/-- The left sides cancel for one choice of the multiples only. -/
theorem multiples (p q r : ℚ) :
    (∀ x y z w : ℚ, 1 * (x + y) + p * (y + z) + q * (z + w) + r * (w + x) = 0) ↔
      (p = -1 ∧ q = 1 ∧ r = -1) := by
  constructor
  · intro h
    have hy := h 0 1 0 0
    have hz := h 0 0 1 0
    have hw := h 0 0 0 1
    exact ⟨by linear_combination hy, by linear_combination hz - hy,
      by linear_combination hw - hz + hy⟩
  · rintro ⟨rfl, rfl, rfl⟩ x y z w
    ring

/-- The whole check. -/
theorem certificate :
    -- the multiples are determined, and they are the keyed ones
    (∀ p q r : ℚ,
      (∀ x y z w : ℚ, 1 * (x + y) + p * (y + z) + q * (z + w) + r * (w + x) = 0) ↔
        (p = -1 ∧ q = 1 ∧ r = -1)) ∧
    -- the right sides, added up in the same way
    (1 * 1 + (-1) * 1 + 1 * 1 + (-1) * 0 : ℚ) = 1 ∧
    -- the system has no solution
    (¬ ∃ x y z w : ℚ, x + y = 1 ∧ y + z = 1 ∧ z + w = 1 ∧ w + x = 0) := by
  refine ⟨multiples, by norm_num, ?_⟩
  rintro ⟨x, y, z, w, h1, h2, h3, h4⟩
  have left := (multiples (-1) 1 (-1)).mpr ⟨rfl, rfl, rfl⟩ x y z w
  rw [h1, h2, h3, h4] at left
  norm_num at left

end Arche.Developments.LinearSystems.Check07
