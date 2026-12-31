import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Series

/-- Both series start at 2, by writing the index as `n + 2` for `n : ℕ`. -/
theorem certificate :
    ¬ Summable (fun n : ℕ => (2 + Real.log (n + 2)) / (n + 2)) ∧
      Summable (fun n : ℕ => 7 * (2 + Real.log (n + 2)) / (n + 2) ^ (9 / 8 : ℝ)) := by
  have x_one (n : ℕ) : (1 : ℝ) ≤ (n + 2 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have log_nonnegative (n : ℕ) : 0 ≤ Real.log (n + 2) := Real.log_nonneg (x_one n)
  constructor
  · intro finite
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 2).mp
    have finiteShift : Summable (fun n : ℕ => (2 + Real.log (n + 2)) / ((n + 2 : ℕ) : ℝ)) := by
      simpa using finite
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) finiteShift
    push_cast
    exact div_le_div_of_nonneg_right (by linarith [log_nonnegative n]) (by positivity)
  · have power (s : ℝ) (hs : s < -1) :
        Summable (fun n : ℕ => ((n : ℝ) + 2) ^ s) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (summable_nat_add_iff 2).mpr (Real.summable_nat_rpow.mpr hs)
    have bound := ((power (-9 / 8) (by norm_num)).mul_left 14).add
      ((power (-17 / 16) (by norm_num)).mul_left 112)
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) bound
    · exact div_nonneg (mul_nonneg (by norm_num) (by linarith [log_nonnegative n])) (by positivity)
    · let x : ℝ := n + 2
      have hx : 0 < x := by dsimp [x]; positivity
      have hl := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 16)
      change 7 * (2 + Real.log x) / x ^ (9 / 8 : ℝ) ≤
        14 * x ^ (-9 / 8 : ℝ) + 112 * x ^ (-17 / 16 : ℝ)
      rw [show (-9 / 8 : ℝ) = -(9 / 8) by ring, Real.rpow_neg hx.le,
        show (-17 / 16 : ℝ) = 1 / 16 + -(9 / 8) by ring, Real.rpow_add hx, Real.rpow_neg hx.le]
      have hp : 0 ≤ (x ^ (9 / 8 : ℝ))⁻¹ := by positivity
      rw [div_eq_mul_inv, ← mul_assoc 112]
      nlinarith [mul_le_mul_of_nonneg_right hl hp]

end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Series
