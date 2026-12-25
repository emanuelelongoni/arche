import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Round

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.approx.convergents.name-for-every-number`, stated in the
opening.
-/

open Real

/-- The error of `355/113`, between two decimal numbers. -/
theorem error_355 : (0.00000026 : ℝ) < |π - 355 / 113| ∧ |π - 355 / 113| < 0.00000027 := by
  have l := pi_gt_d20
  have u := pi_lt_d20
  rw [abs_of_neg (by linarith)]
  constructor <;> linarith

/-- The claim `m1`. -/
theorem certificate :
    -- for every real x and every q ≥ 1 one of the fractions p/q is at most 1/(2q) away
    (∀ (x : ℝ) (q : ℤ), 1 ≤ q → ∃ p : ℤ, |x - p / q| ≤ 1 / (2 * q)) ∧
    -- and for every q ≥ 1 there is an x for which no p gives less
    (∀ q : ℤ, 1 ≤ q → ∃ x : ℝ, ∀ p : ℤ, 1 / (2 * q) ≤ |x - p / q|) ∧
    -- the error of 355/113
    ((0.00000026 : ℝ) < |π - 355 / 113| ∧ |π - 355 / 113| < 0.00000027) ∧
    -- it is more than 16000 times better than the promise 1/(2 · 113)
    16000 * |π - 355 / 113| < 1 / 226 := by
  refine ⟨fun x q hq => ⟨round (q * x), ?_⟩, fun q hq => ⟨1 / (2 * q), fun p => ?_⟩, error_355,
    by linarith [error_355.2]⟩
  · have Q : (0 : ℝ) < q := by exact_mod_cast hq
    have h := abs_sub_round ((q : ℝ) * x)
    have e : x - round ((q : ℝ) * x) / q = (q * x - round ((q : ℝ) * x)) / q := by field_simp
    rw [e, abs_div, abs_of_pos Q, div_le_iff₀ Q]
    refine h.trans_eq ?_
    field_simp
  · have Q : (0 : ℝ) < q := by exact_mod_cast hq
    have e : (1 : ℝ) / (2 * q) - p / q = (1 - 2 * p) * (1 / (2 * q)) := by field_simp
    have one : (1 : ℝ) ≤ |1 - 2 * (p : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show 1 - 2 * p ≠ 0 by omega)
    have pos : (0 : ℝ) < 1 / (2 * q) := by positivity
    rw [e, abs_mul, abs_of_pos pos]
    exact le_mul_of_one_le_left pos.le one

end Arche.Developments.NameForEveryNumber.Claim1
