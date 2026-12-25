import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RootsCoincide.Claim1

open Polynomial

/-!
Certificate for the claim `m1` of `dev.fld.embeddings.perfect.roots-coincide`, stated in the opening.

Polynomials have real coefficients, `C c` is the constant polynomial `c`, and "whole numbers" are
integers.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- the polynomial of the opening is `(X - 2)² (X + 3)`
    (X ^ 3 - X ^ 2 - C 8 * X + C 12 : ℝ[X]) = (X - C 2) ^ 2 * (X + C 3) ∧
    -- its derivative is `3X² - 2X - 8 = (X - 2)(3X + 4)`
    derivative (X ^ 3 - X ^ 2 - C 8 * X + C 12 : ℝ[X]) = C 3 * X ^ 2 - C 2 * X - C 8 ∧
    (C 3 * X ^ 2 - C 2 * X - C 8 : ℝ[X]) = (X - C 2) * (C 3 * X + C 4) ∧
    -- both vanish at `2` and at no other real number
    (∀ x : ℝ, ((X ^ 3 - X ^ 2 - C 8 * X + C 12 : ℝ[X]).eval x = 0 ∧
      (derivative (X ^ 3 - X ^ 2 - C 8 * X + C 12 : ℝ[X])).eval x = 0) ↔ x = 2) ∧
    -- for different whole numbers `r` and `s`, the only common real root of `(X - r)² (X - s)` and
    -- its derivative is `r`
    ∀ r s : ℤ, r ≠ s → ∀ x : ℝ,
      (((X - C (r : ℝ)) ^ 2 * (X - C (s : ℝ))).eval x = 0 ∧
        (derivative ((X - C (r : ℝ)) ^ 2 * (X - C (s : ℝ)))).eval x = 0) ↔ x = r := by
  have two : (C 2 : ℝ[X]) = 2 := rfl
  have three : (C 3 : ℝ[X]) = 3 := rfl
  have four : (C 4 : ℝ[X]) = 4 := rfl
  have eight : (C 8 : ℝ[X]) = 8 := rfl
  have twelve : (C 12 : ℝ[X]) = 12 := rfl
  have general (r s : ℝ) (hrs : r ≠ s) (x : ℝ) :
      (((X - C r) ^ 2 * (X - C s)).eval x = 0 ∧
        (derivative ((X - C r) ^ 2 * (X - C s))).eval x = 0) ↔ x = r := by
    have e : (derivative ((X - C r) ^ 2 * (X - C s))).eval x =
        2 * (x - r) * (x - s) + (x - r) ^ 2 := by
      simp [derivative_mul, derivative_pow]
    rw [e]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    constructor
    · rintro ⟨h1, h2⟩
      rcases mul_eq_zero.mp h1 with h | h
      · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
      · rw [h, mul_zero, zero_add] at h2
        exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
    · rintro rfl
      simp
  have factor : (X ^ 3 - X ^ 2 - C 8 * X + C 12 : ℝ[X]) = (X - C 2) ^ 2 * (X + C 3) := by
    rw [two, three, eight, twelve]
    ring
  refine ⟨factor, ?_, ?_, fun x => ?_, fun r s hrs x => general r s (by exact_mod_cast hrs) x⟩
  · simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul, derivative_X,
      derivative_C]
    rw [two, three, eight]
    norm_num
    rw [two, three]
  · rw [two, three, four, eight]
    ring
  · have h := general 2 (-3) (by norm_num) x
    rwa [C_neg, sub_neg_eq_add, ← factor] at h

end Arche.Developments.RootsCoincide.Claim1
