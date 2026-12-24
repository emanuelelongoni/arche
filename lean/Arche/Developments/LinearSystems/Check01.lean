import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check01

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-01`.

The system `x + y + z = 3`, `y - z = 0`, `x + 2y = 3` over an arbitrary field `K`, for instance the
rational numbers. For every value of `z` exactly one pair `(x, y)` completes it to a solution, namely
`(3 - 2z, z)`. For `z = 0, 1, 2` these are the keyed pairs `(3, 0)`, `(1, 1)`, `(-1, 2)`.
-/

variable {K : Type*} [Field K]

/-- For every `z` the solutions are described by `x = 3 - 2z` and `y = z`. -/
theorem general (x y z : K) :
    (x + y + z = 3 ∧ y - z = 0 ∧ x + 2 * y = 3) ↔ (x = 3 - 2 * z ∧ y = z) := by
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨by linear_combination h1 - h2, by linear_combination h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- The whole check. -/
theorem certificate :
    -- the row `z = 0`
    (∀ x y : K, (x + y + 0 = 3 ∧ y - 0 = 0 ∧ x + 2 * y = 3) ↔ (x = 3 ∧ y = 0)) ∧
    -- the row `z = 1`
    (∀ x y : K, (x + y + 1 = 3 ∧ y - 1 = 0 ∧ x + 2 * y = 3) ↔ (x = 1 ∧ y = 1)) ∧
    -- the row `z = 2`
    (∀ x y : K, (x + y + 2 = 3 ∧ y - 2 = 0 ∧ x + 2 * y = 3) ↔ (x = -1 ∧ y = 2)) ∧
    -- the explanation: every `z`
    (∀ x y z : K, (x + y + z = 3 ∧ y - z = 0 ∧ x + 2 * y = 3) ↔ (x = 3 - 2 * z ∧ y = z)) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, general⟩
  · rw [general, show (3 : K) - 2 * 0 = 3 by ring]
  · rw [general, show (3 : K) - 2 * 1 = 1 by ring]
  · rw [general, show (3 : K) - 2 * 2 = -1 by ring]

end Arche.Developments.LinearSystems.Check01
