import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Circle

open Complex
theorem certificate :
    (∀ c : ℂ, c ≠ 0 → ∀ r : ℝ, 0 < r →
      Set.Infinite {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r ∧ exp (1/z) = c}) ∧
    ∀ c : ℝ, c ≠ 0 → ∀ z : ℂ, ‖exp (1/z)‖ = Real.exp c ↔
      z ≠ 0 ∧ ‖z - 1/(2*(c:ℂ))‖ = 1/(2*|c|) := by
  constructor
  · intro c hc r hr hf
    obtain ⟨B,hB⟩ := (hf.image (fun z : ℂ => ‖z⁻¹‖)).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt ((max B r⁻¹ - (log c).im) / (2*Real.pi))
    let w := log c + n * (2 * Real.pi * I)
    have hi : max B r⁻¹ < ‖w‖ := by
      apply lt_of_lt_of_le _ (im_le_norm w)
      rw [div_lt_iff₀ (by positivity)] at hn
      have e : w.im = (log c).im + n * (2*Real.pi) := by simp [w]
      rw [e]
      linarith
    obtain ⟨h1,h2⟩ := max_lt_iff.mp hi
    have hw : 0 < ‖w‖ := lt_trans (by positivity) h2
    apply h1.not_ge
    apply hB
    refine ⟨w⁻¹, ⟨by rw [norm_inv]; positivity, ?_, ?_⟩, by simp⟩
    · rw [norm_inv, inv_lt_comm₀ hw hr]
      exact h2
    · rw [one_div, inv_inv]
      simp [w, exp_add, exp_nat_mul_two_pi_mul_I, exp_log hc]
  · intro c hc z
    rw [norm_exp, Real.exp_eq_exp, one_div]
    by_cases hz : z = 0
    · simp [hz, Ne.symm hc]
    rw [and_iff_right hz, inv_re, div_eq_iff (normSq_pos.mpr hz).ne']
    have hpos := abs_pos.mpr hc
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm,
      div_pow, mul_pow, sq_abs]
    have e : (1 : ℂ)/(2*c) = ((1/(2*c) : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    field_simp
    constructor
    · intro h; linear_combination -4*c*h
    · intro h
      apply mul_left_cancel₀ (show -4*c ≠ 0 by positivity)
      linear_combination h

end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare1.Circle
