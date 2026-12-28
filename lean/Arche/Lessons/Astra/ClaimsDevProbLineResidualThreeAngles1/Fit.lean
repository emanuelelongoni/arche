import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Fit

def rss (c d : ℝ) : ℝ :=
  (1-c-d*(-2))^2 + (3-c-d*(-1))^2 + (2-c-d*0)^2 + (5-c-d*1)^2 + (4-c-d*2)^2

theorem fit :
    rss 3 (4/5) = 18/5 ∧
    ∀ c d : ℝ, 18/5 ≤ rss c d ∧ (rss c d = 18/5 ↔ c = 3 ∧ d = 4/5) := by
  have eq (c d : ℝ) : rss c d = 18/5 + 5*(c-3)^2 + 10*(d-4/5)^2 := by
    unfold rss
    ring
  refine ⟨by norm_num [eq], ?_⟩
  intro c d
  rw [eq]
  constructor
  · nlinarith [sq_nonneg (c-3), sq_nonneg (d-4/5)]
  constructor
  · intro h
    constructor
    · by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn), sq_nonneg (d-4/5)]
    · by_contra hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn), sq_nonneg (c-3)]
  · rintro ⟨rfl,rfl⟩
    norm_num

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Fit
