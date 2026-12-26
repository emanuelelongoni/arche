import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Mixture

/-- Squared Euclidean error for the linear combination of the two patterns. -/
noncomputable def err (x y : ℝ) :=
  (5-(x+y))^2 + (1-(x-y))^2 + (3-(-x+y))^2 + (-1-(-x-y))^2

theorem certificate :
    ((5+1-3+1 : ℝ) = 4 ∧ (5-1+3+1 : ℝ) = 8 ∧
      (1^2+1^2+(-1)^2+(-1)^2 : ℝ) = 4 ∧
      (1^2+(-1)^2+1^2+(-1)^2 : ℝ) = 4 ∧ (1-1-1+1 : ℝ) = 0) ∧
    (((5-(1+2), 1-(1-2), 3-(-1+2), -1-(-1-2)) : ℝ × ℝ × ℝ × ℝ) = (2,2,2,2)) ∧
    √(err 1 2) = 4 ∧
    ∀ x y, 16 ≤ err x y ∧ (err x y = 16 ↔ x = 1 ∧ y = 2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.sqrt_eq_iff_eq_sq (by unfold err; positivity) (by norm_num)]
    norm_num [err]
  · intro x y
    have h : err x y = 16 + 4*(x-1)^2 + 4*(y-2)^2 := by unfold err; ring
    rw [h]
    have hx := sq_nonneg (x-1)
    have hy := sq_nonneg (y-2)
    refine ⟨by linarith, fun he => ?_, ?_⟩
    · constructor <;> nlinarith
    · rintro ⟨rfl,rfl⟩
      norm_num

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Mixture
