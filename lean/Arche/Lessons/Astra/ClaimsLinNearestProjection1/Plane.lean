import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Plane

/-- Squared distance to a(1,1,0) + b(0,1,1). -/
noncomputable def err (a b : ℝ) := (3-a)^2 + (a+b)^2 + b^2

theorem certificate :
    ((2, 2+(-1), -1) : ℝ × ℝ × ℝ) = (2,1,-1) ∧
    ((3-2,0-1,0-(-1)) : ℝ × ℝ × ℝ) = (1,-1,1) ∧
    (1+(-1) : ℝ) = 0 ∧ (-1+1 : ℝ) = 0 ∧ err 2 (-1) = 3 ∧
    (∀ a b, 3 ≤ err a b ∧ (err a b = 3 ↔ a = 2 ∧ b = -1)) ∧
    (∀ a, err (3/2) 0 ≤ err a 0 ∧ (err a 0 = err (3/2) 0 ↔ a = 3/2)) ∧
    3 < err (3/2) 0 ∧ (0-3/2+(0-0) : ℝ) ≠ 0 ∧
    ¬ ∃ a b : ℝ, a = 3 ∧ a+b = 0 ∧ b = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [err],
    ?_, ?_, by norm_num [err], by norm_num, ?_⟩
  · intro a b
    rw [show err a b = 3 + (a-2)^2 + (b+1)^2 + (a+b-1)^2 by unfold err; ring]
    have ha := sq_nonneg (a-2)
    have hb := sq_nonneg (b+1)
    have hc := sq_nonneg (a+b-1)
    refine ⟨by linarith, fun h => ?_, ?_⟩
    · constructor <;> nlinarith
    · rintro ⟨rfl,rfl⟩
      norm_num
  · intro a
    unfold err
    exact ⟨by nlinarith [sq_nonneg (a-3/2)], by constructor <;> intro h <;> nlinarith⟩
  · rintro ⟨a,b,rfl,h,rfl⟩
    norm_num at h

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Plane
