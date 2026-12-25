import Arche.Lessons.First.W4Topology.AtAPoint

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.AllAround.Claim2

/-!
Certificate for the claim `m2` of `dev.top.nearness.axioms.all-around`: neighbourhoods and open sets.

`IsNbhd t x N` says that some set `U`, open for `t`, has `x ∈ U ⊆ N`. The topology of the real line
is the one that Mathlib gives; `line` is the topology of the distance `|x - y|`.
-/

open Arche.Lessons.First.W4Topology.Neighbourhoods
open Arche.Lessons.First.W4Topology.AtAPoint

/-- These neighbourhoods are Mathlib's. -/
theorem isNbhd_iff_mem_nhds {X : Type*} (t : TopologicalSpace X) (x : X) (N : Set X) :
    IsNbhd t x N ↔ N ∈ 𝓝 x := by
  rw [mem_nhds_iff]
  exact ⟨fun ⟨U, h, hx, k⟩ => ⟨U, k, h, hx⟩, fun ⟨U, k, h, hx⟩ => ⟨U, h, hx, k⟩⟩

/-- The claim `m2`. -/
theorem certificate :
    (∀ (X : Type*) (t : TopologicalSpace X) (N : Set X),
      IsOpen[t] N ↔ ∀ x ∈ N, IsNbhd t x N) ∧
    line = (inferInstance : TopologicalSpace ℝ) ∧
    (∀ t : ℝ, IsNbhd inferInstance t {x : ℝ | -1 ≤ x ∧ x ≤ 1} ↔ -1 < t ∧ t < 1) ∧
    -- the reason at the point 1
    ∀ U : Set ℝ, IsOpen U → 1 ∈ U → ∃ y ∈ U, 1 < y := by
  refine ⟨fun X t N => isOpen_iff_isNbhd t N, line_eq, fun t => ?_, fun U hU h1 => ?_⟩
  · rw [isNbhd_iff_mem_nhds]
    exact Icc_mem_nhds_iff
  · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU 1 h1
    refine ⟨1 + r / 2, h ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr

end Arche.Developments.AllAround.Claim2
