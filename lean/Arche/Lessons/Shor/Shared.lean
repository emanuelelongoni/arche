import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Shared lemmas for the files on Shor's algorithm

The function `ex t = e^{2πit}` and its elementary properties.
-/

open Finset Real

namespace Arche.Lessons.Shor.Shared

/-- `ex t = e^{2πit}`. -/
noncomputable def ex (t : ℝ) : ℂ := Complex.exp (2 * π * t * Complex.I)

lemma norm_ex (t : ℝ) : ‖ex t‖ = 1 := by
  unfold ex; rw [show (2 * π * t : ℂ) = ((2 * π * t : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_int (k : ℤ) : ex k = 1 := by
  unfold ex
  rw [show (2 * π * (k : ℝ) * Complex.I : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma ex_nat_mul (j : ℕ) (t : ℝ) : ex (j * t) = ex t ^ j := by
  unfold ex; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma ex_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) : ex (∑ i ∈ s, g i) = ∏ i ∈ s, ex (g i) := by
  unfold ex; rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum, sum_mul]

lemma ex_half : ex (1 / 2) = -1 := by
  unfold ex; rw [show (2 * π * ((1 / 2 : ℝ) : ℂ) * Complex.I) = π * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- `‖e^{2πit} - 1‖ = 2 |sin πt|`. -/
lemma norm_ex_sub_one (t : ℝ) : ‖ex t - 1‖ = 2 * |sin (π * t)| := by
  have : ex t = Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ)) := by
    unfold ex; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  congr 3; ring

end Arche.Lessons.Shor.Shared
