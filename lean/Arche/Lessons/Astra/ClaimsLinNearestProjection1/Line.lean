import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Line

noncomputable def err (t : ℝ) := (4-t)^2 + (3-2*t)^2

theorem certificate :
    (4*1+3*2 : ℝ) = 10 ∧ (1^2+2^2 : ℝ) = 5 ∧
    ((2*1,2*2) : ℝ × ℝ) = (2,4) ∧ ((4-2,3-4) : ℝ × ℝ) = (2,-1) ∧
    (2*1+(-1)*2 : ℝ) = 0 ∧ err 2 = 5 ∧
    ∀ t, 5 ≤ err t ∧ (err t = 5 ↔ t = 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num [err], ?_⟩
  intro t
  rw [show err t = 5 + 5*(t-2)^2 by unfold err; ring]
  exact ⟨by nlinarith [sq_nonneg (t-2)], by constructor <;> intro h <;> nlinarith⟩

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Line
