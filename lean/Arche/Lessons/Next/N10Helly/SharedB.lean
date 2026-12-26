import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Coordinates in the plane, used by several certificates of this folder. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N10Helly.SharedB
open scoped RealInnerProductSpace

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma dist_sq (v w : Plane) : dist v w ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma mem_disc {v w : Plane} {r : ℝ} (hr : 0 ≤ r) :
    v ∈ Metric.closedBall w r ↔ (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← dist_sq, pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero]

lemma plane_ext {v w : Plane} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> assumption

end Arche.Lessons.Next.N10Helly.SharedB
