import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Three
noncomputable section

theorem certificate (u v w : ℝ) :
    ((∀ a b : ℝ, u*a + v*b + w*(a+b) = a) ↔
      ∃ t : ℝ, u = 1-t ∧ v = -t ∧ w = t) ∧
    ∀ t : ℝ, 2/3 ≤ (1-t)^2 + (-t)^2 + t^2 ∧
      ((1-t)^2 + (-t)^2 + t^2 = 2/3 ↔ t = 1/3) := by
  constructor
  · constructor
    · intro h
      exact ⟨w, by linarith [h 1 0], by linarith [h 0 1], rfl⟩
    · rintro ⟨t,rfl,rfl,rfl⟩ a b
      ring
  intro t
  refine ⟨by nlinarith [sq_nonneg (3*t-1)], ?_, ?_⟩
  · intro h
    have e : (3*t-1)^2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp e]
  · rintro rfl
    norm_num
end
end Arche.Lessons.Astra.ClaimsStraightLine1.Three
