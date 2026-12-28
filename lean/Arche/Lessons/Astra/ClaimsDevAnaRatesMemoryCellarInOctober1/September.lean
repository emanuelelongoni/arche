import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober1.September

open Real

theorem certificate :
    let ω : ℝ := 2 * π / 365
    let δ : ℝ := 75 * π / 180
    let a := ω / tan δ
    (0.0046 < a ∧ a < 0.0047) ∧
    (149 < log 2 / a ∧ log 2 / a < 151) ∧
    (0.258 < cos δ ∧ cos δ < 0.259) ∧
    (0.86 < exp (-30*a) ∧ exp (-30*a) < 0.88) := by
  intro ω δ a
  have d : δ = π / 4 + π / 6 := by unfold δ; ring
  have l₂ : 1.4142 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have u₂ : √2 < 1.4143 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have l₃ : 1.7320 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have u₃ : √3 < 1.7321 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have hc : cos δ = √2 * (√3 - 1) / 4 := by
    rw [d, cos_add, cos_pi_div_four, sin_pi_div_four, cos_pi_div_six, sin_pi_div_six]
    ring
  have c : 0.258 < cos δ ∧ cos δ < 0.259 := by
    rw [hc]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr l₂) (sub_pos.mpr l₃)]
    · nlinarith [mul_pos (sub_pos.mpr u₂) (sub_pos.mpr u₃)]
  have ht : tan δ = 2 + √3 := by
    rw [tan_eq_sin_div_cos, div_eq_iff (by linarith [c.1] : cos δ ≠ 0), hc,
      d, sin_add, cos_pi_div_four, sin_pi_div_four, cos_pi_div_six, sin_pi_div_six]
    linear_combination -(√2 / 4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ha : 0.00461 < a ∧ a < 0.00462 := by
    unfold a ω
    rw [ht, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith [pi_gt_d4, pi_lt_d4]
  have pos : 0 < a := by linarith [ha.1]
  refine ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_, c, ?_⟩
  · rw [lt_div_iff₀ pos, div_lt_iff₀ pos]
    constructor <;> linarith [ha.1, ha.2, log_two_gt_d9, log_two_lt_d9]
  · constructor
    · linarith [add_one_le_exp (-30*a), ha.2]
    · rw [neg_mul, exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (30*a), ha.1]

end Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober1.September
