import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RepeatingAStep.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.contract.banach.repeating-a-step`, stated after the theorem
and at the end of the section on the second proof.

The proof follows the reading. A point `y` that `T` moves by `d` is within `9/5 · d` of the fixed
point, and each step brings a walker nearer to the fixed point by the factor `4/9`.
-/

/-- The step `1 + 1/x`. -/
noncomputable def T (x : ℝ) : ℝ := 1 + 1 / x

/-- The fixed point. -/
noncomputable def p : ℝ := (1 + √5) / 2

theorem three_halves_le_p : 3 / 2 ≤ p := by
  have : 2 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold p
  linarith

theorem T_p : T p = p := by
  have sq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have h : p ^ 2 = p + 1 := by unfold p; linarith
  have : p ≠ 0 := by linarith [three_halves_le_p]
  unfold T
  field_simp
  linarith

theorem nearer {y : ℝ} (hy : 3 / 2 ≤ y) : |T y - p| ≤ 4 / 9 * |y - p| := by
  have hp := three_halves_le_p
  have pp : 0 < p := by linarith
  have py : 0 < y := by linarith
  have e : T y - p = (p - y) / (y * p) := by
    nth_rewrite 1 [← T_p]
    unfold T
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos py pp), abs_sub_comm p y, div_le_iff₀ (mul_pos py pp)]
  have h : 9 / 4 ≤ y * p := by nlinarith
  nlinarith [abs_nonneg (y - p)]

theorem verdict {y : ℝ} (hy : 3 / 2 ≤ y) : |y - p| ≤ 9 / 5 * |y - T y| := by
  linarith [abs_sub_le y (T y) p, nearer hy]

theorem mem {y : ℝ} (h : 3 / 2 ≤ y ∧ y ≤ 2) : 3 / 2 ≤ T y ∧ T y ≤ 2 := by
  have pos : 0 < y := by linarith
  have a : 1 / 2 ≤ 1 / y := one_div_le_one_div_of_le pos h.2
  have b : 1 / y ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor <;> unfold T <;> linarith

theorem walk (n : ℕ) :
    (3 / 2 ≤ T^[n] 2 ∧ T^[n] 2 ≤ 2) ∧ |T^[n] 2 - p| ≤ (4 / 9) ^ n * |2 - p| := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    exact ⟨mem ih.1, by linarith [nearer ih.1.1]⟩

/-- The claim `m3`. -/
theorem certificate :
    -- the error after ten steps from 2, estimated before the walk begins
    |T^[10] 2 - (1 + √5) / 2| ≤ 9 / 5 * (4 / 9) ^ 10 * (1 / 2) ∧
    (9 / 5 * (4 / 9) ^ 10 * (1 / 2) : ℝ) < 0.0003 ∧
    -- the error of 8/5, judged by one step
    |8 / 5 - (1 + √5) / 2| ≤ 9 / 5 * (1 / 40) ∧
    (9 / 5 * (1 / 40) : ℝ) = 0.045 := by
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · have first : |(2 : ℝ) - T 2| = 1 / 2 := by unfold T; norm_num
    have h := verdict (y := 2) (by norm_num)
    rw [first] at h
    refine (walk 10).2.trans ?_
    calc (4 / 9 : ℝ) ^ 10 * |2 - p| ≤ (4 / 9) ^ 10 * (9 / 5 * (1 / 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 9 / 5 * (4 / 9) ^ 10 * (1 / 2) := by ring
  · have step : |(8 / 5 : ℝ) - T (8 / 5)| = 1 / 40 := by unfold T; norm_num [abs_div]
    have h := verdict (y := 8 / 5) (by norm_num)
    rwa [step] at h

end Arche.Developments.RepeatingAStep.Claim3
