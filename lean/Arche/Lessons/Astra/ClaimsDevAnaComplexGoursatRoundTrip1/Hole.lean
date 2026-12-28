import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Hole
open Complex Metric
open scoped Real ComplexConjugate

lemma reciprocal (r : ℝ) (hr : 0 < r) :
    (∮ z in C(0, r), (1 : ℂ) / z) = 2 * π * I := by
  simpa only [sub_zero, one_div] using circleIntegral.integral_sub_center_inv 0 hr.ne'

lemma conjugate (r : ℝ) (hr : 0 < r) :
    (∮ z in C(0, r), conj z) = 2 * π * I * (r:ℂ)^2 := by
  calc
    _ = ∮ z in C(0, r), (r : ℂ)^2 * (1/z) := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      have hn := mem_sphere_zero_iff_norm.mp hz
      have h : z ≠ 0 := norm_pos_iff.mp (hr.trans_eq hn.symm)
      rw [← hn, ← Complex.mul_conj']
      field_simp
    _ = _ := by rw [circleIntegral.integral_const_mul, reciprocal r hr, mul_comm]

lemma obstruction : ¬ ∃ F : ℂ → ℂ, ∀ z ≠ 0, HasDerivAt F (1/z) z := by
  rintro ⟨F,hF⟩
  have h : (∮ z in C(0, 1), (1 : ℂ) / z) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := F) zero_le_one
    intro z hz
    exact (hF z (norm_pos_iff.mp (zero_lt_one.trans_eq
      (mem_sphere_zero_iff_norm.mp hz).symm))).hasDerivWithinAt
  rw [reciprocal 1 one_pos] at h
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) h

lemma logarithm (a : ℂ) (r : ℝ) (h : 0 ∉ ball a r) :
    ∃ F : ℂ → ℂ, ∀ z ∈ ball a r, HasDerivAt F (1/z) z ∧ exp (F z) = z := by
  refine ⟨fun z => log (z/a) + log a, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by rintro rfl; exact h hz
  have ha : r ≤ ‖a‖ := by simpa [mem_ball] using h
  have hl : ‖z-a‖ < ‖a‖ := (mem_ball_iff_norm.mp hz).trans_le ha
  have ha0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hl)
  have hs : z/a ∈ slitPlane := by
    have hu : ‖(z-a)/a‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha0)]
      exact hl
    simpa [sub_div, ha0] using mem_slitPlane_of_norm_lt_one hu
  constructor
  · have d := (Complex.hasDerivAt_log hs).comp z ((hasDerivAt_id' z).div_const a)
    exact (d.add_const (log a)).congr_deriv (by field_simp)
  · rw [exp_add, exp_log (div_ne_zero hz0 ha0), exp_log ha0, div_mul_cancel₀ _ ha0]

theorem hole :
    (∀ r : ℝ, 0 < r → (∮ z in C(0, r), (1 : ℂ) / z) = 2 * π * I ∧
      (∮ z in C(0, r), conj z) = 2 * π * I * (r:ℂ)^2) ∧
    (¬ ∃ F : ℂ → ℂ, ∀ z ≠ 0, HasDerivAt F (1/z) z) ∧
    (∀ (a : ℂ) (r : ℝ), 0 ∉ ball a r →
      ∃ F : ℂ → ℂ, ∀ z ∈ ball a r, HasDerivAt F (1/z) z ∧ exp (F z) = z) :=
  ⟨fun r hr => ⟨reciprocal r hr, conjugate r hr⟩, obstruction, logarithm⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Hole
