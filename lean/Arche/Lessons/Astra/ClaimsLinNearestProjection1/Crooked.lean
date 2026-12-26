import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Crooked

noncomputable def err (x y : ℝ) := (5-(x+y))^2 + (7-y)^2 + (9-0)^2

theorem certificate :
    ((-2+7,7,0) : ℝ × ℝ × ℝ) = (5,7,0) ∧
    ∀ x y : ℝ,
      ((5-(x+y) = 0 ∧ 5-(x+y)+(7-y) = 0) ↔ (x+y = 5 ∧ x+2*y = 12)) ∧
      ((x+y = 5 ∧ x+2*y = 12) ↔ (x = -2 ∧ y = 7)) ∧
      81 ≤ err x y ∧ (err x y = 81 ↔ x = -2 ∧ y = 7) := by
  refine ⟨by norm_num, fun x y => ?_⟩
  have ha := sq_nonneg (5-(x+y))
  have hb := sq_nonneg (7-y)
  unfold err
  refine ⟨?_, ?_, by linarith, ?_⟩
  · constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  · constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  · constructor
    · intro he
      have hy : y = 7 := by nlinarith
      subst y
      exact ⟨by nlinarith, rfl⟩
    · rintro ⟨rfl,rfl⟩
      norm_num

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Crooked
