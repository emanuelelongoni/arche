import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwoHalves.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.factors.pid-unique.two-halves`, stated in
the opening.
-/

open Complex

/-- The claim `m1`, with `u = e^{it}` for a real number `t`. The first line says what `u` is, the last
part splits the other three of the six factors in the same way. -/
theorem certificate (t : ℝ) (u : ℂ) (hu : u = exp (t * I)) :
    (u = Real.cos t + I * Real.sin t ∧ u * u⁻¹ = 1) ∧
    ((Real.sin t : ℂ) = 1 / (2 * I) * u⁻¹ * (u - 1) * (u + 1) ∧
      (Real.cos t : ℂ) = 1 / 2 * u⁻¹ * (u - I) * (u + I) ∧
      ((Real.cos t + Real.sin t - 1 : ℝ) : ℂ) = (1 - I) / 2 * u⁻¹ * (u - 1) * (u - I) ∧
      (Real.sin (2 * t) : ℂ) = -(I / 2) * (u ^ 2)⁻¹ * (u - 1) * (u + 1) * (u - I) * (u + I)) ∧
    (((Real.cos t + Real.sin t + 1 : ℝ) : ℂ) = (1 - I) / 2 * u⁻¹ * (u + 1) * (u + I) ∧
      ((1 + Real.cos t - Real.sin t : ℝ) : ℂ) = (1 + I) / 2 * u⁻¹ * (u + 1) * (u - I) ∧
      ((1 - Real.cos t + Real.sin t : ℝ) : ℂ) = -((1 + I) / 2) * u⁻¹ * (u - 1) * (u + I)) := by
  have h1 : u = Real.cos t + I * Real.sin t := by
    rw [hu, exp_mul_I, ofReal_cos, ofReal_sin, mul_comm I]
  have h2 : u * (Real.cos t - I * Real.sin t) = 1 := by
    have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    rw [h1]
    linear_combination h - (Real.sin t : ℂ) ^ 2 * I_sq
  have h0 : u ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : u⁻¹ = Real.cos t - I * Real.sin t := inv_eq_of_mul_eq_one_right h2
  have h4 : u * u⁻¹ = 1 := mul_inv_cancel₀ h0
  have hi : 1 / (2 * I) = -I / 2 := by
    have := I_ne_zero
    field_simp
    rw [I_sq, neg_neg]
  -- `cos t` and `sin t` by `u` and its inverse
  have c : (Real.cos t : ℂ) = (u + u⁻¹) / 2 := by rw [h3]; nth_rw 1 [h1]; ring
  have s : (Real.sin t : ℂ) = -I / 2 * (u - u⁻¹) := by
    rw [h3]
    nth_rw 1 [h1]
    linear_combination (Real.sin t : ℂ) * I_sq
  have s2 : (Real.sin (2 * t) : ℂ) = 2 * Real.sin t * Real.cos t := by
    rw [Real.sin_two_mul]
    push_cast
    ring
  refine ⟨⟨h1, h4⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hi, s]
    field_simp
    ring
  · rw [c]
    field_simp
    linear_combination I_sq
  · simp only [ofReal_add, ofReal_sub, ofReal_one]
    rw [c, s]
    field_simp
    linear_combination (1 - u) * I_sq
  · rw [s2, c, s]
    field_simp
    linear_combination (1 - u ^ 2) * I_sq
  · simp only [ofReal_add, ofReal_one]
    rw [c, s]
    field_simp
    linear_combination (1 + u) * I_sq
  · simp only [ofReal_add, ofReal_sub, ofReal_one]
    rw [c, s]
    field_simp
    linear_combination (1 + u) * I_sq
  · simp only [ofReal_add, ofReal_sub, ofReal_one]
    rw [c, s]
    field_simp
    linear_combination (u - 1) * I_sq

end Arche.Developments.TwoHalves.Claim1
