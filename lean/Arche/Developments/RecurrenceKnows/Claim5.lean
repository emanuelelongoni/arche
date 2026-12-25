import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RecurrenceKnows.Claim5

/-!
Certificate for the claim `m5` of `dev.comb.genfun.solutions.recurrence-knows`, stated in the problem
"Whole numbers near the root of two".
-/

theorem sq_sqrt_two : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- Whole numbers are determined by the number `a + b √2`. -/
theorem unique {a b c d : ℤ} (h : (a : ℝ) + b * √2 = c + d * √2) : a = c ∧ b = d := by
  have hb : b = d := by
    by_contra hne
    have hne' : ((b - d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
    refine irrational_sqrt_two ⟨((c - a : ℤ) : ℚ) / ((b - d : ℤ) : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hne']
    push_cast
    linear_combination -h
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

/-- The claim `m5`, for the two sequences of whole numbers given by the common recursion. -/
theorem certificate (x y : ℕ → ℤ) (hx0 : x 0 = 1) (hy0 : y 0 = 0)
    (hx : ∀ n, x (n + 1) = x n + 2 * y n) (hy : ∀ n, y (n + 1) = x n + y n) :
    -- the powers, and that no other whole numbers give them
    (∀ n, (1 + √2) ^ n = (x n : ℝ) + y n * √2) ∧
    (∀ n, (1 - √2) ^ n = (x n : ℝ) - y n * √2) ∧
    (∀ (n : ℕ) (a b : ℤ), (1 + √2) ^ n = (a : ℝ) + b * √2 → a = x n ∧ b = y n) ∧
    -- the recurrence
    (∀ n, 2 ≤ n → x n = 2 * x (n - 1) + x (n - 2)) ∧
    (∀ n, 2 ≤ n → y n = 2 * y (n - 1) + y (n - 2)) ∧
    -- the equation, and the distance of the squares from `2`
    (∀ n, x n ^ 2 - 2 * y n ^ 2 = (-1) ^ n) ∧
    (∀ n, 1 ≤ n → y n ≠ 0 ∧ |((x n : ℝ) / y n) ^ 2 - 2| = 1 / (y n : ℝ) ^ 2) := by
  have hp : ∀ n, (1 + √2) ^ n = (x n : ℝ) + y n * √2 := by
    intro n
    induction n with
    | zero => simp [hx0, hy0]
    | succ n ih =>
      rw [pow_succ, ih, hx, hy]; push_cast
      linear_combination (y n : ℝ) * sq_sqrt_two
  have hm : ∀ n, (1 - √2) ^ n = (x n : ℝ) - y n * √2 := by
    intro n
    induction n with
    | zero => simp [hx0, hy0]
    | succ n ih =>
      rw [pow_succ, ih, hx, hy]; push_cast
      linear_combination (y n : ℝ) * sq_sqrt_two
  -- the product of the two powers
  have hr : ∀ n, (x n : ℝ) ^ 2 - 2 * (y n : ℝ) ^ 2 = (-1) ^ n := by
    intro n
    have : ((1 + √2) * (1 - √2)) ^ n = ((x n : ℝ) + y n * √2) * (x n - y n * √2) := by
      rw [mul_pow, hp, hm]
    rw [show (1 + √2) * (1 - √2) = (-1 : ℝ) by linear_combination -sq_sqrt_two] at this
    rw [this]
    linear_combination (y n : ℝ) ^ 2 * sq_sqrt_two
  have pos : ∀ n, 1 ≤ x n ∧ 0 ≤ y n := by
    intro n
    induction n with
    | zero => simp [hx0, hy0]
    | succ n ih => rw [hx, hy]; omega
  refine ⟨hp, hm, fun n a b h => unique (h.symm.trans (hp n)), fun n hn => ?_, fun n hn => ?_,
    fun n => by exact_mod_cast hr n, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    linear_combination hx (k + 1) + 2 * hy k - hx k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    linear_combination hy (k + 1) + hx k - hy k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h0 : y (k + 1) ≠ 0 := by
      have := pos k
      rw [hy]; omega
    have h0' : (y (k + 1) : ℝ) ≠ 0 := by exact_mod_cast h0
    refine ⟨h0, ?_⟩
    have : ((x (k + 1) : ℝ) / y (k + 1)) ^ 2 - 2 = (-1) ^ (k + 1) / (y (k + 1) : ℝ) ^ 2 := by
      rw [← hr]; field_simp
    rw [this, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]

end Arche.Developments.RecurrenceKnows.Claim5
