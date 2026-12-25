import Arche.Developments.WhatOrdinaryIntegersKnow.Claim1
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatOrdinaryIntegersKnow.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.whole.norm.what-ordinary-integers-know`, stated in the
section "Where the others are".
-/

open Complex

/-- `ω = (-1 + i√3)/2`. -/
noncomputable def ω : ℂ := (-1 + I * (√3 : ℝ)) / 2

theorem ω_sum : 1 + ω + ω ^ 2 = 0 := by
  have h : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold ω
  linear_combination (I ^ 2 / 4) * h + (3 / 4) * I_sq

theorem ω_im : ω.im = √3 / 2 := by simp [ω]

theorem ω_sq_im : (ω ^ 2).im = -(√3 / 2) := by
  rw [show ω ^ 2 = -ω - 1 by linear_combination ω_sum]
  simp [ω_im]

/-- The claim `m4`. -/
theorem certificate :
    ω ^ 3 = 1 ∧ 1 + ω + ω ^ 2 = 0 ∧
    -- there is exactly one real cube root of 2
    (∃! θ : ℝ, θ ^ 3 = 2) ∧
    ∀ θ : ℝ, θ ^ 3 = 2 →
      -- the complex numbers with the cube 2 are exactly these three
      (∀ z : ℂ, z ^ 3 = 2 ↔ z = θ ∨ z = ω * θ ∨ z = ω ^ 2 * θ) ∧
      -- and they are different
      ((θ : ℂ) ≠ ω * θ ∧ (θ : ℂ) ≠ ω ^ 2 * θ ∧ ω * θ ≠ ω ^ 2 * θ) ∧
      (1 + θ) * (1 + ω * θ) * (1 + ω ^ 2 * θ) = 3 ∧
      (1 + ω * θ) * (1 + ω ^ 2 * θ) = 1 - θ + (θ : ℂ) ^ 2 ∧
      -- neither `1 + ωθ` nor `1 + ω²θ` is real
      (¬ ∃ r : ℝ, 1 + ω * θ = r) ∧ ¬ ∃ r : ℝ, 1 + ω ^ 2 * θ = r := by
  have ω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sum
  refine ⟨ω3, ω_sum, Claim1.exists_cube_root, fun θ h => ?_⟩
  have h' : (θ : ℂ) ^ 3 = 2 := by exact_mod_cast h
  have pos : 0 < θ := by
    by_contra hc
    have := Odd.pow_nonpos (by decide : Odd 3) (not_lt.mp hc)
    linarith
  have s : (0 : ℝ) < √3 / 2 * θ := by positivity
  have i1 : (ω * θ).im = √3 / 2 * θ := by rw [im_mul_ofReal, ω_im]
  have i2 : (ω ^ 2 * θ).im = -(√3 / 2 * θ) := by rw [im_mul_ofReal, ω_sq_im, neg_mul]
  refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have : (z - θ) * ((z - ω * θ) * (z - ω ^ 2 * θ)) = 0 := by
      linear_combination hz - ω3 * (θ : ℂ) ^ 3 - h' - (z * θ * (z - θ * ω)) * ω_sum
    rcases mul_eq_zero.mp this with e | e
    · exact Or.inl (sub_eq_zero.mp e)
    · exact Or.inr ((mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp)
  · rintro (rfl | rfl | rfl)
    · exact h'
    · linear_combination (θ : ℂ) ^ 3 * ω3 + h'
    · linear_combination (θ : ℂ) ^ 3 * (ω ^ 3 + 1) * ω3 + h'
  · have := congrArg im e
    rw [i1, ofReal_im] at this
    linarith
  · have := congrArg im e
    rw [i2, ofReal_im] at this
    linarith
  · have := congrArg im e
    rw [i1, i2] at this
    linarith
  · linear_combination ((θ : ℂ) + θ ^ 2) * ω_sum + ((θ : ℂ) ^ 2 + θ ^ 3) * ω3 + h'
  · linear_combination (θ : ℂ) * ω_sum + (θ : ℂ) ^ 2 * ω3
  · rintro ⟨r, e⟩
    have := congrArg im e
    rw [add_im, i1, ofReal_im, one_im] at this
    linarith
  · rintro ⟨r, e⟩
    have := congrArg im e
    rw [add_im, i2, ofReal_im, one_im] at this
    linarith

end Arche.Developments.WhatOrdinaryIntegersKnow.Claim4
