import Arche.Lessons.TopologicalCombinatorics.Antipodal
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! comb.topological.sphere-bound.proof: a colouring of a graph gives a covering of a sphere. -/

open Set Metric
namespace Arche.Lessons.TopologicalCombinatorics.SphereBound
open Shared

/-- Step 1. In each colouring with `d + 1` colours two neighbours have the same colour. -/
lemma sameColour {V : Type*} {G : SimpleGraph V} {d : ℕ} {U : V → Set (S d)}
    (oU : ∀ v, IsOpen (U v)) (cov : ⋃ v, U v = univ)
    (adj : ∀ v w x, x ∈ U v → -x ∈ U w → G.Adj v w) (c : V → Fin (d+1)) :
    ∃ v w, G.Adj v w ∧ c v = c w := by
  let A : Fin (d+1) → Set (S d) := fun i => ⋃ (v) (_ : c v = i), U v
  have oA (i) : IsOpen (A i) := isOpen_iUnion fun v => isOpen_iUnion fun _ => oU v
  have covA : ⋃ i, A i = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨v,hv⟩ := mem_iUnion.mp (cov.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨c v, mem_iUnion₂.mpr ⟨v,rfl,hv⟩⟩
  obtain ⟨i,x,hx,hx'⟩ := Antipodal.covering A (fun i => Or.inl (oA i)) covA
  obtain ⟨v,hv,xv⟩ := mem_iUnion₂.mp hx
  obtain ⟨w,hw,xw⟩ := mem_iUnion₂.mp hx'
  exact ⟨v, w, adj v w x xv xw, hv.trans hw.symm⟩

/-- comb.topological.sphere-bound.proof: if open sets `U v` cover the sphere of dimension `d`
and opposite points only lie in the sets of neighbours, then `d + 1` colours are not enough. -/
theorem bound {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ} (_hd : 1 ≤ d)
    (U : V → Set (S d)) (oU : ∀ v, IsOpen (U v)) (cov : ⋃ v, U v = univ)
    (adj : ∀ v w, (∃ x, x ∈ U v ∧ -x ∈ U w) → G.Adj v w) : ¬G.Colorable (d+1) := by
  rintro ⟨c⟩
  obtain ⟨v,w,a,e⟩ := sameColour oU cov (fun v w x h h' => adj v w ⟨x,h,h'⟩) c
  exact c.valid a e

end Arche.Lessons.TopologicalCombinatorics.SphereBound
