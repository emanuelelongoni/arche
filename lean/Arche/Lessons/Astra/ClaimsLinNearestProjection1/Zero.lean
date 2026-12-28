import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Zero

theorem certificate :
    (2*2+1+2*2 : ℝ) = 9 ∧
    (∀ t : ℝ, 2*(2*t)+t+2*(2*t) = 9 ↔ t = 1) ∧
    (∀ x y z u v w : ℝ, 2*x+y+2*z = 9 → 2*u+v+2*w = 9 →
      2*(x-u)+(y-v)+2*(z-w) = 0) ∧
    ∀ x y z : ℝ, 2*x+y+2*z = 9 →
      x^2+y^2+z^2 = 9 + (x-2)^2 + (y-1)^2 + (z-2)^2 ∧
      9 ≤ x^2+y^2+z^2 ∧ (x^2+y^2+z^2 = 9 ↔ x=2 ∧ y=1 ∧ z=2) := by
  refine ⟨by norm_num, fun t => by constructor <;> intro <;> linarith,
    fun x y z u v w h k => by linarith, ?_⟩
  intro x y z h
  have ha := sq_nonneg (x-2)
  have hb := sq_nonneg (y-1)
  have hc := sq_nonneg (z-2)
  refine ⟨by linarith, by linarith, fun he => ?_, ?_⟩
  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Zero
