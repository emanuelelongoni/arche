import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Rational

theorem points (x y : ℝ) (h : x^2 + y^2 = 1) (hy : y ≠ 1) :
    (((∃ a : ℚ, x = a) ∧ (∃ b : ℚ, y = b)) ↔ ∃ s : ℚ, x / (1-y) = s) ∧
    (∀ m n : ℤ, n ≠ 0 → x / (1-y) = (m : ℝ) / n →
      x = 2*m*n / ((m : ℝ)^2 + (n : ℝ)^2) ∧
      y = ((m : ℝ)^2 - (n : ℝ)^2) / ((m : ℝ)^2 + (n : ℝ)^2)) := by
  have inv (s : ℝ) (e : x / (1-y) = s) :
      x = 2*s / (1+s^2) ∧ y = (s^2-1)/(1+s^2) := by
    have d : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
    rw [← e]
    constructor
    · apply (eq_div_iff (by positivity)).mpr
      field_simp
      linear_combination x * h
    · apply (eq_div_iff (by positivity)).mpr
      field_simp
      linear_combination (y - 1) * h
  constructor
  · constructor
    · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      exact ⟨a / (1-b), by push_cast; rfl⟩
    · rintro ⟨s,e⟩
      obtain ⟨u,v⟩ := inv s e
      exact ⟨⟨2*s/(1+s^2), by push_cast; exact u⟩, ⟨(s^2-1)/(1+s^2), by push_cast; exact v⟩⟩
  · intro m n hn e
    have dn : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    obtain ⟨u,v⟩ := inv _ e
    constructor
    · rw [u]; field_simp; ring
    · rw [v]; field_simp; ring

end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Rational
