import Arche.Developments.WhatWasDropped.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim12

/-!
Certificate for the claim `m12` of `dev.ana.deriv.newton.what-was-dropped`, stated in the problem
"Round and round".
-/

open Polynomial Real

/-- The step `(x - 1/x)/2`. -/
noncomputable def T (x : ℝ) : ℝ := (x - 1 / x) / 2

/-- A step doubles the angle. -/
theorem double {t : ℝ} (hs : sin t ≠ 0) (hc : cos t ≠ 0) :
    T (cos t / sin t) = cos (2 * t) / sin (2 * t) := by
  unfold T
  rw [cos_two_mul', sin_two_mul]
  field_simp

/-- The claim `m12`. -/
theorem certificate :
    -- the walk is Newton's method for `x² + 1`
    (∀ x : ℝ, x ≠ 0 → newton (X ^ 2 + 1 : ℝ[X]) x = T x) ∧
    -- a step doubles the angle, and half a turn changes nothing
    (∀ t : ℝ, sin t ≠ 0 → cos t ≠ 0 → T (cos t / sin t) = cos (2 * t) / sin (2 * t)) ∧
    (∀ t : ℝ, cos (t + π) / sin (t + π) = cos t / sin t) ∧
    -- a start from which the walk returns after two steps, and its angle
    (T (1 / √3) = -(1 / √3) ∧ T (-(1 / √3)) = 1 / √3 ∧ cos (π / 3) / sin (π / 3) = 1 / √3) ∧
    -- a start from which it breaks off after two steps, and its angle
    (T (1 + √2) = 1 ∧ T 1 = 0 ∧ (X ^ 2 + 1 : ℝ[X]).derivative.eval 0 = 0 ∧
      cos (π / 8) / sin (π / 8) = 1 + √2) := by
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have p3 : 0 < √3 := by positivity
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have p2 : 0 < √2 := by positivity
  refine ⟨fun x hx => ?_, fun t => double, fun t => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [newton, T]; field_simp; ring
  · rw [cos_add_pi, sin_add_pi, neg_div_neg_eq]
  · unfold T; field_simp; rw [s3]; norm_num
  · unfold T; field_simp; rw [s3]; norm_num
  · rw [cos_pi_div_three, sin_pi_div_three]; field_simp
  · unfold T; field_simp; linear_combination s2
  · unfold T; norm_num
  · simp
  · have hs : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    have hc : 0 < cos (π / 8) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h := double hs.ne' hc.ne'
    rw [show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four, sin_pi_div_four,
      div_self (by positivity)] at h
    have pos : 0 < cos (π / 8) / sin (π / 8) := div_pos hc hs
    generalize cos (π / 8) / sin (π / 8) = x at h pos
    unfold T at h
    field_simp at h
    have e : (x - (1 + √2)) * (x - (1 - √2)) = 0 := by linear_combination h - s2
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · nlinarith

end Arche.Developments.WhatWasDropped.Claim12
