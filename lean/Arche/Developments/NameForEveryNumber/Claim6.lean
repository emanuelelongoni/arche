import Arche.Lessons.ContinuedFractions.Pi

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.approx.convergents.name-for-every-number`, stated in the
pause on the two meanings of "best". That a number is `0.0088…` means that it is at least `0.0088`
and less than `0.0089`; the certificate proves both strictly.
-/

open Real
open Arche.Lessons.Approximation.ContinuedFraction (p q)

/-- The claim `m6`. -/
theorem certificate :
    -- |7π - 22| = 0.0088… and |99π - 311| = 0.0176…
    ((0.0088 : ℝ) < |7 * π - 22| ∧ |7 * π - 22| < 0.0089) ∧
    ((0.0176 : ℝ) < |99 * π - 311| ∧ |99 * π - 311| < 0.0177) ∧
    -- |π - 22/7| = 0.0012… and |π - 311/99| = 0.0001…
    ((0.0012 : ℝ) < |π - 22 / 7| ∧ |π - 22 / 7| < 0.0013) ∧
    ((0.0001 : ℝ) < |π - 311 / 99| ∧ |π - 311 / 99| < 0.0002) ∧
    -- no denominator below 106 gives less than |7π - 22|
    ∀ p q : ℤ, 1 ≤ q → q < 106 → |7 * π - 22| ≤ |q * π - p| := by
  have l := pi_gt_d20
  have u := pi_lt_d20
  refine ⟨?_, ?_, ?_, ?_, fun r s h1 h2 => ?_⟩
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  · have T := Arche.Lessons.ContinuedFractions.Pi.table
    rw [show List.range 5 = [0, 1, 2, 3, 4] by decide] at T
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at T
    obtain ⟨-, ⟨P, Q⟩, ⟨-, Q'⟩, -⟩ := T
    have c := Arche.Lessons.ContinuedFractions.Comparison.compare
      Arche.Lessons.Approximation.Pi.piIrrational 1 r s h1 (by rw [Q']; exact h2)
    rw [P, Q] at c
    exact_mod_cast c

end Arche.Developments.NameForEveryNumber.Claim6
