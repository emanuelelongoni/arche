import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-!
# The distance from a set, with the value 1 for the empty set

The convention `d(x, ∅) = 1` of `top.dimension.shrinking.proof` and
`top.dimension.separation.proof`.
-/

noncomputable section
namespace Arche.Lessons.CoveringDimension.Shared
open Set Metric Classical

variable {X : Type*} [MetricSpace X]

/-- The distance of `x` from `C`, and `1` if `C` is empty. -/
def dst (C : Set X) (x : X) : ℝ := if C = ∅ then 1 else infDist x C

theorem dst_continuous (C : Set X) : Continuous (dst C) := by
  unfold dst
  split_ifs
  · exact continuous_const
  · exact continuous_infDist_pt C

theorem dst_nonneg (C : Set X) (x : X) : 0 ≤ dst C x := by
  unfold dst
  split_ifs
  · exact zero_le_one
  · exact infDist_nonneg

/-- The distance is `0` exactly on the closure. -/
theorem dst_eq_zero {C : Set X} {x : X} : dst C x = 0 ↔ x ∈ closure C := by
  unfold dst
  split_ifs with h
  · simp [h]
  · exact (mem_closure_iff_infDist_zero (ne_empty_iff_nonempty.1 h)).symm

theorem dst_pos {C : Set X} {x : X} : 0 < dst C x ↔ x ∉ closure C := by
  rw [← dst_eq_zero, (dst_nonneg C x).lt_iff_ne, ne_comm]

/-- A point of `C` is at least as far away as the distance says. -/
theorem dst_le_dist {C : Set X} {x z : X} (hz : z ∈ C) : dst C x ≤ dist x z := by
  unfold dst
  rw [ite_eq_right (ne_empty_iff_nonempty.2 ⟨z, hz⟩)]
  exact infDist_le_dist_of_mem hz

end Arche.Lessons.CoveringDimension.Shared
