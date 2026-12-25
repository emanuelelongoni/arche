import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

namespace Arche.Developments.HoldTogether.Claim2

/-!
# Spanning trees are bases

The space is `V →₀ ℝ`, the finite real combinations of the vertices, and `e_x` is
`Finsupp.single x 1`. The vertex set may be infinite.
-/

variable {V : Type*}

/-- `v` gives each edge `xy` of `G` one of the two vectors `e_x - e_y` and `e_y - e_x`. -/
def Directs (G : SimpleGraph V) (v : Sym2 V → V →₀ ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, ∃ x y, e = s(x, y) ∧ v e = Finsupp.single x 1 - Finsupp.single y 1

/-- The linear function that adds up the coordinates of the vertices in the component of `x`. -/
noncomputable def total (H : SimpleGraph V) (x : V) : (V →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (Set.indicator {z | H.Reachable x z} 1)

theorem total_sub (H : SimpleGraph V) (x a b : V) :
    total H x (Finsupp.single a 1 - Finsupp.single b 1) =
      Set.indicator {z | H.Reachable x z} (1 : V → ℝ) a -
        Set.indicator {z | H.Reachable x z} (1 : V → ℝ) b := by
  simp [total]

/-- It is `0` on the vector of each edge of `H`. -/
theorem total_adj (H : SimpleGraph V) (x : V) {a b : V} (h : H.Reachable a b) :
    total H x (Finsupp.single a 1 - Finsupp.single b 1) = 0 := by
  classical
  have : H.Reachable x a ↔ H.Reachable x b := ⟨fun r => r.trans h, fun r => r.trans h.symm⟩
  simp [total_sub, Set.indicator_apply, this]

/-- It is `1` on `e_x - e_y` if `y` lies in another component. -/
theorem total_apart (H : SimpleGraph V) {x y : V} (h : ¬ H.Reachable x y) :
    total H x (Finsupp.single x 1 - Finsupp.single y 1) = 1 := by
  classical
  simp [total_sub, h]

variable {G : SimpleGraph V} {v : Sym2 V → V →₀ ℝ}

/-- Along a walk with edges in `S` the differences add up: `e_x - e_y` is a combination of the
vectors of `S`. -/
theorem mem_span (hv : Directs G v) {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) {x y : V}
    (h : (fromEdgeSet S).Reachable x y) :
    Finsupp.single x 1 - Finsupp.single y 1 ∈ Submodule.span ℝ (v '' S) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | @cons a b c e _ ih =>
    have m : s(a, b) ∈ S := ((fromEdgeSet_adj S).mp e).1
    have one : Finsupp.single a (1 : ℝ) - Finsupp.single b 1 ∈ Submodule.span ℝ (v '' S) := by
      have g : v s(a, b) ∈ Submodule.span ℝ (v '' S) := Submodule.subset_span ⟨_, m, rfl⟩
      obtain ⟨p, q, e, w⟩ := hv _ (hS m)
      rw [w] at g
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact g
      · simpa using Submodule.neg_mem _ g
    simpa using Submodule.add_mem _ one ih

/-- No cycle means independent. -/
theorem acyclic_iff (hv : Directs G v) {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (fromEdgeSet S).IsAcyclic ↔ LinearIndependent ℝ (fun e : S => v e) := by
  have rest (e : Sym2 V) :
      (fromEdgeSet S).deleteEdges {e} = fromEdgeSet (S \ {e}) := by
    ext a b
    simp only [deleteEdges_adj, fromEdgeSet_adj, Set.mem_sdiff]
    tauto
  constructor
  · -- Take the edge `xy` out. Then `total` is `0` on all others, and not on this one.
    intro ac
    rw [linearIndependent_iff']
    intro s g zero e he
    obtain ⟨x, y, exy, w⟩ := hv _ (hS e.2)
    have adj : (fromEdgeSet S).Adj x y :=
      (fromEdgeSet_adj S).mpr ⟨exy ▸ e.2, G.ne_of_adj (G.mem_edgeSet.mp (exy ▸ hS e.2))⟩
    have apart := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac adj)
    have := congrArg (total ((fromEdgeSet S).deleteEdges {s(x, y)}) x) zero
    rw [map_sum, Finset.sum_eq_single e, map_smul, w, total_apart _ apart] at this
    · simpa using this
    · intro f _ ne
      obtain ⟨a, b, fab, u⟩ := hv _ (hS f.2)
      rw [map_smul, u, total_adj, smul_zero]
      refine Adj.reachable (deleteEdges_adj.mpr ⟨(fromEdgeSet_adj S).mpr
        ⟨fab ▸ f.2, G.ne_of_adj (G.mem_edgeSet.mp (fab ▸ hS f.2))⟩, ?_⟩)
      rw [← fab, ← exy]
      exact fun h => ne (Subtype.ext h)
    · exact fun h => absurd he h
  · -- On a cycle the vector of one edge is a combination of the others.
    intro li
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro x y adj
    rw [isBridge_iff, rest]
    intro r
    have m : s(x, y) ∈ S := ((fromEdgeSet_adj S).mp adj).1
    have h := mem_span hv (Set.sdiff_subset.trans hS) r
    refine (linearIndepOn_iff_notMem_span.mp li) _ m ?_
    obtain ⟨p, q, e, w⟩ := hv _ (hS m)
    rw [w]
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · simpa using Submodule.neg_mem _ h

/-- A basis of a subspace is independent in the whole space. -/
theorem independent_of_basis {M ι : Type*} [AddCommGroup M] [Module ℝ M] (W : Submodule ℝ M)
    (b : Module.Basis ι ℝ W) (u : ι → M) (h : ∀ i, (b i : M) = u i) : LinearIndependent ℝ u := by
  have same : W.subtype ∘ b = u := funext h
  rw [← same]
  exact b.linearIndependent.map' W.subtype W.ker_subtype

/-- m2. Let each edge of `G` have one of its two vectors. For a set `S` of edges of `G`, the graph
with these edges has no cycle exactly if their vectors are linearly independent. If `G` is connected,
then `S` is the set of edges of a spanning tree of `G` exactly if the vectors of `S` are a basis of the
span of the vectors of all edges. -/
theorem certificate (G : SimpleGraph V) (v : Sym2 V → V →₀ ℝ) (hv : Directs G v)
    (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) :
    ((fromEdgeSet S).IsAcyclic ↔ LinearIndependent ℝ (fun e : S => v e)) ∧
    (G.Connected →
      ((∃ T ≤ G, T.IsTree ∧ T.edgeSet = S) ↔
        ∃ b : Module.Basis S ℝ (Submodule.span ℝ (v '' G.edgeSet)),
          ∀ e : S, (b e : V →₀ ℝ) = v e)) := by
  refine ⟨acyclic_iff hv hS, fun conn => ⟨?_, ?_⟩⟩
  · rintro ⟨T, le, tree, rfl⟩
    have li := (acyclic_iff hv hS).mp (by rw [fromEdgeSet_edgeSet]; exact tree.isAcyclic)
    have sp : Submodule.span ℝ (Set.range fun e : T.edgeSet => v e) =
        Submodule.span ℝ (v '' G.edgeSet) := by
      rw [← Set.image_eq_range]
      refine le_antisymm (Submodule.span_mono (Set.image_mono hS)) (Submodule.span_le.mpr ?_)
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨x, y, -, w⟩ := hv e he
      rw [w]
      exact mem_span hv hS (by rw [fromEdgeSet_edgeSet]; exact tree.connected.preconnected x y)
    refine ⟨(Module.Basis.span li).map (LinearEquiv.ofEq _ _ sp), fun e => ?_⟩
    simp
  · rintro ⟨b, hb⟩
    have li := independent_of_basis _ b _ hb
    have edges : (fromEdgeSet S).edgeSet = S := by
      rw [edgeSet_fromEdgeSet]
      exact sdiff_eq_left.mpr
        (Set.disjoint_left.mpr fun e he d => G.not_isDiag_of_mem_edgeSet (hS he) d)
    refine ⟨fromEdgeSet S, ?_, ⟨?_, (acyclic_iff hv hS).mpr li⟩, edges⟩
    · rw [← edgeSet_subset_edgeSet, edges]; exact hS
    have := conn.nonempty
    refine ⟨fun x y => ?_⟩
    by_contra apart
    -- `total` is `0` on the vectors of `S`, so on the whole span, and there is `e_x - e_y`.
    have zero : (total (fromEdgeSet S) x).comp (Submodule.subtype _) =
        (0 : Submodule.span ℝ (v '' G.edgeSet) →ₗ[ℝ] ℝ) := by
      refine b.ext fun e => ?_
      obtain ⟨p, q, epq, w⟩ := hv _ (hS e.2)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, hb, w, LinearMap.zero_apply]
      exact total_adj _ _ (Adj.reachable ((fromEdgeSet_adj S).mpr
        ⟨epq ▸ e.2, G.ne_of_adj (G.mem_edgeSet.mp (epq ▸ hS e.2))⟩))
    have m := mem_span hv (le_refl G.edgeSet) (x := x) (y := y)
      (by rw [fromEdgeSet_edgeSet]; exact conn.preconnected x y)
    have := LinearMap.congr_fun zero ⟨_, m⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] at this
    rw [total_apart _ apart] at this
    exact one_ne_zero this

end Arche.Developments.HoldTogether.Claim2
