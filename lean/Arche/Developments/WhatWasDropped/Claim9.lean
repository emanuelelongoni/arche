import Arche.Developments.WhatWasDropped.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.deriv.newton.what-was-dropped`, stated in the section
"Which root?".
-/

open Polynomial

/-- The polynomial `(z - a)(z - b)`. -/
noncomputable def f (a b : ℂ) : ℂ[X] := (X - C a) * (X - C b)

theorem value (a b z : ℂ) : (f a b).eval z = (z - a) * (z - b) := by simp [f]

theorem slope (a b z : ℂ) : (f a b).derivative.eval z = 2 * z - a - b := by
  simp [f]; ring

/-- The claim `m9`. -/
theorem certificate (a b : ℂ) (ne : a ≠ b) :
    -- here `r = 1`
    (∀ z h : ℂ, (f a b).eval (z + h) =
      (f a b).eval z + (f a b).derivative.eval z * h + 1 * h ^ 2) ∧
    -- the slope is 0 only halfway between the zeros
    (∀ z : ℂ, (f a b).derivative.eval z = 0 ↔ z = (a + b) / 2) ∧
    (∀ z : ℂ, z ≠ (a + b) / 2 →
      -- the distances from the two zeros
      newton (f a b) z - a = (z - a) ^ 2 / (f a b).derivative.eval z ∧
      newton (f a b) z - b = (z - b) ^ 2 / (f a b).derivative.eval z ∧
      -- and their quotient (the next point is not `b` either)
      (z ≠ b → newton (f a b) z ≠ b ∧
        (newton (f a b) z - a) / (newton (f a b) z - b) = ((z - a) / (z - b)) ^ 2)) ∧
    -- what the size of the coordinate says
    (∀ z : ℂ, z ≠ b → (‖z - a‖ < ‖z - b‖ ↔ ‖(z - a) / (z - b)‖ < 1)) ∧
    -- the coordinate is 0 at `a` only, and never 1
    ∀ z : ℂ, z ≠ b → ((z - a) / (z - b) = 0 ↔ z = a) ∧ (z - a) / (z - b) ≠ 1 := by
  have half (z : ℂ) : (f a b).derivative.eval z = 0 ↔ z = (a + b) / 2 := by
    rw [slope]
    constructor <;> intro h
    · linear_combination h / 2
    · rw [h]; ring
  refine ⟨fun z h => by simp only [value, slope]; ring, half, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · have d : (f a b).derivative.eval z ≠ 0 := fun h => hz ((half z).1 h)
    have e1 : newton (f a b) z - a = (z - a) ^ 2 / (f a b).derivative.eval z := by
      unfold newton
      field_simp
      rw [value, slope]; ring
    have e2 : newton (f a b) z - b = (z - b) ^ 2 / (f a b).derivative.eval z := by
      unfold newton
      field_simp
      rw [value, slope]; ring
    refine ⟨e1, e2, fun hb => ⟨?_, ?_⟩⟩
    · rw [← sub_ne_zero, e2]
      exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hb)) d
    · rw [e1, e2, div_div_div_cancel_right₀ d, div_pow]
  · rw [norm_div, div_lt_one (norm_pos_iff.2 (sub_ne_zero.2 hz))]
  · have h := sub_ne_zero.2 hz
    refine ⟨by rw [div_eq_zero_iff, or_iff_left h, sub_eq_zero], fun e => ne ?_⟩
    rw [div_eq_one_iff_eq h] at e
    exact sub_right_injective e

end Arche.Developments.WhatWasDropped.Claim9
