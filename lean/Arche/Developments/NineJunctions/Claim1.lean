import Arche.Lessons.First.W2Sequences.Networks

set_option autoImplicit false

namespace Arche.Developments.NineJunctions.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.sequences.graph.nine-junctions`, stated in the section
"Write it as a map".

The junctions `1, 2, 3` of the page are `0, 1, 2` here, and the wires `a, b, c` are `0, 1, 2`. So
`single 0 x + single 1 y + single 2 z` in `Fin 3 →₀ k` is the current `xa + yb + zc`, and
`single 0 p` is `p · [1]`. The map `d ts tt k` is `d` for the triangle.
-/

open Finsupp Arche.Lessons.First.W2Sequences.Graph Arche.Lessons.First.W2Sequences.Networks

/-- The claim `m1`, over any field `k`. -/
theorem certificate (k : Type*) [Field k] :
    -- `d(a) = [2] - [1]`, `d(b) = [3] - [2]`, `d(c) = [3] - [1]`
    (d ts tt k (single 0 1) = single 1 1 - single 0 1 ∧
      d ts tt k (single 1 1) = single 2 1 - single 1 1 ∧
      d ts tt k (single 2 1) = single 2 1 - single 0 1) ∧
    -- `d(xa + yb + zc) = -(x + z)[1] + (x - y)[2] + (y + z)[3]`
    (∀ x y z : k, d ts tt k (single 0 x + single 1 y + single 2 z) =
      single 0 (-(x + z)) + single 1 (x - y) + single 2 (y + z)) ∧
    -- this is `0` exactly when `y = x` and `z = -x`
    (∀ x y z : k, d ts tt k (single 0 x + single 1 y + single 2 z) = 0 ↔ y = x ∧ z = -x) ∧
    -- the kernel consists of the multiples `x(a + b - c)`
    (∀ u : Fin 3 →₀ k, d ts tt k u = 0 ↔
      ∃ x : k, u = x • (single 0 1 + single 1 1 - single 2 1)) ∧
    -- in everything that arrives the coefficients add up to `0`
    (∀ u : Fin 3 →₀ k, d ts tt k u 0 + d ts tt k u 1 + d ts tt k u 2 = 0) ∧
    -- `[2] - [1]` arrives, and `[1]` does not
    (single 1 1 - single 0 1 ∈ LinearMap.range (d ts tt k) ∧
      single 0 1 ∉ LinearMap.range (d ts tt k)) := by
  have hsum : ∀ u : Fin 3 →₀ k, d ts tt k u 0 + d ts tt k u 1 + d ts tt k u 2 = 0 := by
    intro u
    simp [d_apply, Fin.sum_univ_three]
    ring
  refine ⟨⟨by simp, by simp, by simp⟩, triangle_d k, fun x y z => ?_, fun u => ?_, hsum,
    ⟨single 0 1, by simp⟩, ?_⟩
  · rw [← triangle_ker, LinearMap.mem_ker]
  · rw [← LinearMap.mem_ker, show LinearMap.ker (d ts tt k) = _ from triangle_span k,
      Submodule.mem_span_singleton]
    exact exists_congr fun x => eq_comm
  · rintro ⟨u, hu⟩
    have := hsum u
    rw [hu] at this
    simp at this

end Arche.Developments.NineJunctions.Claim1
