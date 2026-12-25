import Arche.Developments.OpenSetsOnly.Claim1
import Arche.Lessons.First.W4Topology.MetricTopology

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.AllAround.Claim4

/-!
Certificate for the claim `m4` of `dev.top.nearness.axioms.all-around`: the room in a ball, and two
distances with the same open sets.

`ball d x r` is the set of all `y` with `d y x < r`, and a set is open for `metricTopology d` if it
contains a ball around each of its points. The plane is `ℝ × ℝ`. Its distances `d2` (the usual one) and
`dm` (the larger one of the differences of the coordinates) are those of the reading on open sets.
-/

open Arche.Lessons.First.W4Topology.MetricTopology
open Arche.Developments.OpenSetsOnly.Claim1 (d1 d2 dm)

theorem of_metric {X : Type*} {d : X → X → ℝ} (h : OpenSetsOnly.Claim1.IsMetric d) : IsMetric d :=
  ⟨h.nonneg, h.eq_zero, h.symm, h.triangle⟩

/-- The claim `m4`. -/
theorem certificate :
    -- the room that is left at `y`
    (∀ (X : Type*) (d : X → X → ℝ), IsMetric d → ∀ (x y : X) (r : ℝ), d y x < r →
      0 < r - d y x ∧ ball d y (r - d y x) ⊆ ball d x r) ∧
    -- two distances
    (∀ (X : Type*) (d e : X → X → ℝ), IsMetric d → IsMetric e →
      ((∀ U : Set X, IsOpen[metricTopology d] U ↔ IsOpen[metricTopology e] U) ↔
        ∀ x, ∀ r > 0, (∃ s > 0, ball e x s ⊆ ball d x r) ∧ ∃ t > 0, ball d x t ⊆ ball e x r)) ∧
    -- the plane: a square in a disc, a disc in a square
    (∀ x y : ℝ × ℝ, d2 x y = √((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ∧
      dm x y = max |x.1 - y.1| |x.2 - y.2|) ∧
    IsMetric d2 ∧ IsMetric dm ∧
    (∀ x r, ball dm x (r / 2) ⊆ ball d2 x r ∧ ball d2 x r ⊆ ball dm x r) ∧
    ∀ U : Set (ℝ × ℝ), IsOpen[metricTopology d2] U ↔ IsOpen[metricTopology dm] U := by
  have squares (x : ℝ × ℝ) (r : ℝ) : ball dm x (r / 2) ⊆ ball d2 x r ∧ ball d2 x r ⊆ ball dm x r := by
    refine ⟨fun y (hy : dm y x < r / 2) => ?_,
      fun y hy => (OpenSetsOnly.Claim1.dm_le_d2 y x).trans_lt hy⟩
    change d2 y x < r
    linarith [OpenSetsOnly.Claim1.d2_le_d1 y x, OpenSetsOnly.Claim1.d1_le_dm y x]
  refine ⟨fun X d hd x y r h => ⟨sub_pos.2 h, fun z (hz : d z y < r - d y x) => ?_⟩,
    fun X d e hd he => ⟨fun h x r hr => ?_, fun h U => ⟨?_, ?_⟩⟩, fun _ _ => ⟨rfl, rfl⟩,
    of_metric OpenSetsOnly.Claim1.metric_d2, of_metric OpenSetsOnly.Claim1.metric_dm, squares,
    fun U => ⟨?_, ?_⟩⟩
  · change d z x < r
    linarith [hd.triangle z x y]
  · have k : metricTopology d = metricTopology e :=
      TopologicalSpace.ext (funext fun U => propext (h U))
    obtain ⟨s, hs, h1, h2⟩ := (topology_eq_iff hd he).1 k x r hr
    exact ⟨⟨s, hs, h1⟩, s, hs, h2⟩
  · exact open_of_balls fun x r hr => (h x r hr).1
  · exact open_of_balls fun x r hr => (h x r hr).2
  · exact open_of_balls fun x r hr => ⟨r / 2, half_pos hr, (squares x r).1⟩
  · exact open_of_balls fun x r hr => ⟨r, hr, (squares x r).2⟩

end Arche.Developments.AllAround.Claim4
