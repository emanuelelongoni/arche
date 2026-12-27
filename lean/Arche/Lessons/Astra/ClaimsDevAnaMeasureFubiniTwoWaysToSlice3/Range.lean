import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Range
open Real Set

theorem values (ε : ℝ) (he : 0 < ε) :
    {v : ℝ | ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ a < ε ∧ 0 < b ∧ b ≤ 1 ∧ b < ε ∧
      v = π/4 - arctan (a/b)} = Ioo (-(π/4)) (π/4) := by
  ext v
  constructor
  · rintro ⟨a, b, ha, _, _, hb, _, _, rfl⟩
    exact ⟨by linarith [arctan_lt_pi_div_two (a/b)],
      sub_lt_self _ (arctan_pos.mpr (div_pos ha hb))⟩
  · rintro ⟨hl, hu⟩
    let t := tan (π/4 - v)
    have h₀ : 0 < π/4 - v := by linarith
    have h₁ : π/4 - v < π/2 := by linarith
    have ht : 0 < t := tan_pos_of_pos_of_lt_pi_div_two h₀ h₁
    let b := min 1 ε / (1+t)
    have hb : 0 < b := by unfold b; positivity
    have hs : b + t*b = min 1 ε := by
      rw [← one_add_mul, mul_div_cancel₀ _ (by positivity : 1 + t ≠ 0)]
    have ha : 0 < t*b := mul_pos ht hb
    have hs₁ := hs.le.trans (min_le_left _ _)
    have hs₂ := hs.le.trans (min_le_right _ _)
    refine ⟨t*b, b, ha, by linarith, by linarith, hb, by linarith, by linarith, ?_⟩
    rw [mul_div_cancel_right₀ _ hb.ne', arctan_tan (by linarith [pi_pos] : -(π/2) < π/4-v) h₁]
    ring

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Range
