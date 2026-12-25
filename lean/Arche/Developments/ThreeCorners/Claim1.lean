import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.structures.two-factors.three-corners`, stated in the
opening and in the section "What stands at a given place?". The hours are the numbers
`0, 1, ..., 11`, and `x % d` is the remainder of `x` on division by `d`.
-/

/-- The hours that stand in the row `r` and in the column `s` of the table for `m` and `n`. -/
def place (m n r s : ℕ) : Finset ℕ := (Finset.range 12).filter fun x => x % m = r ∧ x % n = s

/-- The claim `m1`. -/
theorem certificate :
    -- the table for 4 and 3: at the place `(r, s)` stands exactly one hour, the remainder of `9 r + 4 s`
    (∀ r < 4, ∀ s < 3, (∃! x, x < 12 ∧ x % 4 = r ∧ x % 3 = s) ∧
      place 4 3 r s = {(9 * r + 4 * s) % 12}) ∧
    -- the hour 9 stands in row 1 and column 0, the hour 4 in row 0 and column 1
    (9 % 4 = 1 ∧ 9 % 3 = 0 ∧ 4 % 4 = 0 ∧ 4 % 3 = 1) ∧
    -- "three" and "one" give the hour 7, by `27 + 4 = 31`
    (place 4 3 3 1 = {7} ∧ 9 * 3 + 4 * 1 = 31 ∧ 31 % 12 = 7) ∧
    -- the table for 6 and 2: two hours at the place `(r, s)` if `r - s` is even, and none otherwise
    (∀ r : ℕ, r < 6 → ∀ s : ℕ, s < 2 → (Even ((r : ℤ) - s) → (place 6 2 r s).card = 2) ∧
      (¬ Even ((r : ℤ) - s) → place 6 2 r s = ∅)) ∧
    -- "one" and "one" can be 1 or 7, "one" and "zero" is a mistake
    place 6 2 1 1 = {1, 7} ∧ place 6 2 1 0 = ∅ := by
  refine ⟨fun r hr s hs => ⟨⟨(9 * r + 4 * s) % 12, by dsimp only; omega, fun y hy => ?_⟩, ?_⟩,
    by decide, by decide, fun r hr s hs => ?_, by decide, by decide⟩
  · dsimp only at hy
    omega
  · interval_cases r <;> interval_cases s <;> decide
  · interval_cases r <;> interval_cases s <;> decide

end Arche.Developments.ThreeCorners.Claim1
