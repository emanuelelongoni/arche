import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Pan
noncomputable section

theorem certificate (u v w : ℝ) :
    ((∀ a b c : ℝ, u*(a+b) + v*(a+c) + w*(b+c) = a) ↔
      u = 1/2 ∧ v = 1/2 ∧ w = -1/2) ∧
    ((1:ℝ)/2)^2 + (1/2)^2 + (-1/2)^2 = 3/4 := by
  refine ⟨⟨?_, ?_⟩, by norm_num⟩
  · intro h
    have ha := h 1 0 0
    have hb := h 0 1 0
    have hc := h 0 0 1
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩ a b c
    ring
end
end Arche.Lessons.Astra.ClaimsStraightLine1.Pan
