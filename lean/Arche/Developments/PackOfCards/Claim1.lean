import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum.NatFactorial

set_option autoImplicit false

open Real
open scoped Nat

namespace Arche.Developments.PackOfCards.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.series.stirling.pack-of-cards`, stated in its opening.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- the number of orders has 68 digits
    (Nat.digits 10 52!).length = 68 ∧
    -- it lies between 8.065e67 and 8.066e67, so it is 8.07e67 when rounded
    ((8.065e67 : ℝ) < (52! : ℕ) ∧ ((52! : ℕ) : ℝ) < 8.066e67) ∧
    -- the formula gives a number between 8.052e67 and 8.053e67, so 8.05e67 when rounded
    ((8.052e67 : ℝ) < √(2 * π * 52) * (52 / exp 1) ^ 52 ∧
      √(2 * π * 52) * (52 / exp 1) ^ 52 < 8.053e67) := by
  have f : 52! = 80658175170943878571660636856403766975289505440883277824000000000000 := by
    norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_⟩
  · rw [f]; norm_num
  · rw [f]; norm_num
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  constructor
  · calc (8.052e67 : ℝ) < 18.0755 * (52 / 2.7182818286) ^ 52 := by norm_num
      _ ≤ _ := by
        gcongr
        apply le_sqrt_of_sq_le
        norm_num at p1 ⊢
        linarith
  · calc √(2 * π * 52) * (52 / exp 1) ^ 52 ≤ 18.0756 * (52 / 2.7182818283) ^ 52 := by
          gcongr
          rw [sqrt_le_left (by norm_num)]
          norm_num at p2 ⊢
          linarith
      _ < _ := by norm_num

end Arche.Developments.PackOfCards.Claim1
