import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.MoreThanTwo.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.cancel.square-roots.more-than-two`, stated in the
paragraph "The clock with fifteen hours".
-/

/-- The claim `m4`. -/
theorem certificate :
    (∀ x : ℤ, 15 ∣ x ^ 2 - 1 ↔ (x % 3 = 1 ∨ x % 3 = 2) ∧ (x % 5 = 1 ∨ x % 5 = 4)) ∧
    -- each combination of remainders belongs to exactly one of the numbers `0, …, 14`
    (∀ x ∈ Finset.range 15, (x % 3 = 1 ∧ x % 5 = 1 ↔ x = 1) ∧ (x % 3 = 1 ∧ x % 5 = 4 ↔ x = 4) ∧
      (x % 3 = 2 ∧ x % 5 = 1 ↔ x = 11) ∧ (x % 3 = 2 ∧ x % 5 = 4 ↔ x = 14)) := by
  refine ⟨fun x => ?_, by decide⟩
  have key : (x ^ 2 - 1) % 15 = ((x % 15) ^ 2 - 1) % 15 :=
    (((Int.mod_modEq x 15).pow 2).sub_right 1).symm
  rw [Int.dvd_iff_emod_eq_zero, key]
  have h3 : x % 3 = x % 15 % 3 := by omega
  have h5 : x % 5 = x % 15 % 5 := by omega
  rw [h3, h5]
  have h0 : 0 ≤ x % 15 := by omega
  have h1 : x % 15 < 15 := by omega
  generalize x % 15 = r at *
  interval_cases r <;> decide

end Arche.Developments.MoreThanTwo.Claim4
