import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.near.completion.the-horizon`, stated in the problem
"Nothing to add".
-/

namespace Arche.Developments.TheHorizon.Claim7

open Filter Topology

/-- The claim `m7`. The space `Y` need not be complete. -/
theorem certificate {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] {i : X → Y}
    (hi : Isometry i) (hd : DenseRange i) : Function.Surjective i := by
  intro y
  -- points `x n` with `i (x n) → y`
  obtain ⟨u, hu, hy⟩ := mem_closure_iff_seq_limit.1 (hd y)
  choose x hx using hu
  -- the `i (x n)` settle, and so do the `x n`
  have settles : CauchySeq x := by
    have := hy.cauchySeq
    simpa only [Metric.cauchySeq_iff, ← hx, hi.dist_eq] using this
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete settles
  refine ⟨p, tendsto_nhds_unique ((hi.continuous.tendsto p).comp hp) ?_⟩
  simpa only [Function.comp_def, hx] using hy

end Arche.Developments.TheHorizon.Claim7
