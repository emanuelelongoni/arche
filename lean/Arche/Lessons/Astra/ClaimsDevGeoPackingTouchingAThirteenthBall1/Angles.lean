import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Angles

open InnerProductGeometry
open scoped Real

/-- Claim m7 and the 20° case in the reading. The same lower bounds hold
without restricting the dimension or assuming a cap of radius 45°. -/
theorem certificate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y p : V) (sep : π/3 ≤ angle x y) :
    (angle x p = π/12 → π/4 ≤ angle y p) ∧
    (angle y p = π/12 → π/4 ≤ angle x p) ∧
    (angle x p = angle y p → π/6 ≤ angle x p ∧ π/6 ≤ angle y p) ∧
    (angle x p = π/9 → 2*π/9 ≤ angle y p) := by
  have triangle := sep.trans (angle_le_angle_add_angle x p y)
  rw [angle_comm p y] at triangle
  refine ⟨?_,?_,?_,?_⟩
  · intro; linarith
  · intro; linarith
  · intro; constructor <;> linarith
  · intro; linarith

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Angles
