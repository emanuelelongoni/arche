import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSierpinskiRestoreTwoPointMaps1.Intervals

noncomputable def radius (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

noncomputable def measurement (x : ℝ) (n : ℕ) : Set ℝ := Set.Ioo (x - radius n) (x + radius n)

theorem certificate (x : ℝ) (n : ℕ) :
    (0 < x → radius n ≤ x → ∀ y ∈ measurement x n, 0 < y) ∧
    (x ≠ 0 → radius n ≤ |x| → 0 ∉ measurement x n) ∧
    (x = 0 → (∃ y ∈ measurement x n, 0 < y) ∧ (∃ y ∈ measurement x n, y ≠ 0)) ∧
    (x < 0 → radius n ≤ -x → ∀ y ∈ measurement x n, ¬ 0 < y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ hr y ⟨hy, _⟩
    exact lt_of_le_of_lt (sub_nonneg.mpr hr) hy
  · rintro hx hr ⟨hl, hu⟩
    rcases lt_or_gt_of_ne hx with h | h
    · rw [abs_of_neg h] at hr
      linarith
    · rw [abs_of_pos h] at hr
      linarith
  · rintro rfl
    have hr : 0 < radius n := by unfold radius; positivity
    have hm : radius n / 2 ∈ measurement 0 n := by constructor <;> linarith
    have hp := half_pos hr
    exact ⟨⟨_, hm, hp⟩, ⟨_, hm, hp.ne'⟩⟩
  · rintro _ hr y ⟨_, hy⟩
    linarith

end Arche.Lessons.Astra.ClaimsDevTopSierpinskiRestoreTwoPointMaps1.Intervals
