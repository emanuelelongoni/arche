import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Back

lemma scale {a b k : ℝ} (h : |1 / b - 1| ≤ k) : |a / b - a| ≤ k * |a| := by
  rw [show a / b - a = (1 / b - 1) * a by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem certificate (a d c p q u d₁ d₂ d₃ d₄ x y : ℝ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hu : u < 1) (h₁ : |d₁| ≤ u) (h₂ : |d₂| ≤ u) (h₃ : |d₃| ≤ u) (h₄ : |d₄| ≤ u)
    (hy : y = q / d * (1 + d₁)) (hx : x = (p - c * y * (1 + d₂)) * (1 + d₃) / a * (1 + d₄)) :
    d / (1 + d₁) * y = q ∧
    a / ((1 + d₃) * (1 + d₄)) * x + c * (1 + d₂) * y = p ∧
    |d / (1 + d₁) - d| ≤ u / (1 - u) * |d| ∧
    |a / ((1 + d₃) * (1 + d₄)) - a| ≤ (1 / (1 - u)^2 - 1) * |a| ∧
    |c * (1 + d₂) - c| ≤ u * |c| := by
  have hu₀ := (abs_nonneg d₁).trans h₁
  have h : 0 < 1 - u := sub_pos.mpr hu
  have h₁' : 0 < 1 + d₁ := by linarith [(abs_le.mp h₁).1]
  obtain ⟨hl,hh⟩ := abs_le.mp h₃
  obtain ⟨hl',hh'⟩ := abs_le.mp h₄
  have h₃' : 0 < 1 + d₃ := by linarith
  have h₄' : 0 < 1 + d₄ := by linarith
  refine ⟨?_,?_,scale ?_,scale ?_,?_⟩
  · rw [hy]
    field_simp
  · rw [hx]
    field_simp
    ring
  · rw [show 1 / (1 + d₁) - 1 = -d₁ / (1 + d₁) by field_simp; ring,
        abs_div,abs_neg,abs_of_pos h₁']
    exact div_le_div₀ hu₀ h₁ h (by linarith [(abs_le.mp h₁).1])
  · have lo : (1-u)^2 ≤ (1+d₃)*(1+d₄) := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) h.le h₃'.le
    have hi : (1+d₃)*(1+d₄) ≤ (1+u)^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) h₄'.le (by positivity)
    have hm : 2 ≤ 1 / (1-u)^2 + 1 / (1+u)^2 := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 3 - u^2 by nlinarith)]
    exact abs_le.mpr ⟨by linarith [one_div_le_one_div_of_le (mul_pos h₃' h₄') hi],
      by linarith [one_div_le_one_div_of_le (sq_pos_of_pos h) lo]⟩
  · rw [show c * (1 + d₂) - c = d₂ * c by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)

end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Back
