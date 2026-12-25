import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

set_option autoImplicit false

namespace Arche.Developments.ChangingPlaces.Claim7

open Submodule SimpleGraph
open scoped Classical

/-!
Certificate for the claim `m7` of `dev.lin.dimension.size.changing-places`, stated in the problem
"Which road can be closed?".

The towns are the elements of a finite set `V` that is not empty. A good network is a tree
(`SimpleGraph.IsTree`): connected, and without cycles.
-/

variable {V : Type*}

/-- The vector of the road between `a` and `b`: `e_a + e_b` over the field with two elements. -/
noncomputable def road : Sym2 V → V → ZMod 2 :=
  Sym2.lift ⟨fun a b => Pi.single a 1 + Pi.single b 1, fun _ _ => add_comm _ _⟩

/-- The linear map that adds up the entries at the towns in `M`. -/
noncomputable def total [Fintype V] (M : Set V) : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ v with v ∈ M, LinearMap.proj v

/-- The space `U` of the vectors whose entries have the sum 0. -/
def sumZero (V : Type*) [Fintype V] : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {x | ∑ v, x v = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ v, (x v + y v) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' c x hx := by
    change ∑ v, c * x v = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- The vectors of the edges in `S` are a basis of `U`: they are independent (in particular
different edges have different vectors), and what they reach is `U`. -/
def IsBasisOfU [Fintype V] (S : Set (Sym2 V)) : Prop :=
  LinearIndepOn (ZMod 2) road S ∧ span (ZMod 2) (road '' S) = sumZero V

theorem road_mk (a b : V) : road s(a, b) = Pi.single a 1 + Pi.single b 1 := rfl

theorem add_self (x : V → ZMod 2) : x + x = 0 := by
  funext v
  exact CharTwo.add_self_eq_zero (x v)

/-- The vectors of the edges of a walk from `a` to `b` have the sum `e_a + e_b`. -/
theorem sum_walk {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (p.edges.map road).sum = Pi.single a 1 + Pi.single b 1 := by
  induction p with
  | nil => simp [add_self]
  | @cons a c b h p ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih, road_mk]
    calc _ = Pi.single a 1 + Pi.single b 1 +
          ((Pi.single c 1 : V → ZMod 2) + Pi.single c 1) := by abel
      _ = _ := by rw [add_self, add_zero]

variable [Fintype V]

theorem total_road (M : Set V) (a b : V) :
    total M (road s(a, b)) = (if a ∈ M then 1 else 0) + (if b ∈ M then 1 else 0) := by
  simp [total, road_mk, LinearMap.sum_apply, Finset.sum_add_distrib]

/-- An edge with both ends in `M`, or with none, goes to 0. -/
theorem total_road_eq_zero {M : Set V} {a b : V} (h : a ∈ M ↔ b ∈ M) :
    total M (road s(a, b)) = 0 := by
  rw [total_road]
  by_cases hm : b ∈ M
  · simp only [h.2 hm, hm, ite_true]; decide
  · simp [h, hm]

theorem road_mem (a b : V) : road s(a, b) ∈ sumZero V := by
  change ∑ v, road s(a, b) v = 0
  simp only [road_mk, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, ite_true]
  decide

/-- The vectors of the edges of a graph without cycles are independent. -/
theorem independent {G : SimpleGraph V} (hG : G.IsAcyclic) :
    LinearIndepOn (ZMod 2) road G.edgeSet := by
  rw [LinearIndepOn, Fintype.linearIndependent_iff]
  rintro g hg ⟨f, hf⟩
  induction f using Sym2.ind with
  | _ a b =>
    have hbr := isAcyclic_iff_forall_adj_isBridge.1 hG hf
    rw [isBridge_iff] at hbr
    set H := G.deleteEdges {s(a, b)} with hH
    have key := congrArg (total {v | H.Reachable a v}) hg
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem ⟨s(a, b), hf⟩ (Finset.mem_univ _)] at key
    · rw [map_smul, total_road,
        ite_eq_left (show a ∈ {v | H.Reachable a v} from Reachable.refl a),
        ite_eq_right (show b ∉ {v | H.Reachable a v} from hbr),
        add_zero, smul_eq_mul, mul_one] at key
      exact key
    · rintro ⟨f', hf'⟩ _ hne
      induction f' using Sym2.ind with
      | _ c d =>
        have hcd : H.Adj c d := by
          rw [hH, deleteEdges_adj]
          exact ⟨hf', fun h => hne (Subtype.ext h)⟩
        rw [map_smul, total_road_eq_zero, smul_zero]
        exact ⟨fun h => h.trans hcd.reachable, fun h => h.trans hcd.symm.reachable⟩

/-- The vectors of the edges of a connected graph reach exactly `U`. -/
theorem span_eq {G : SimpleGraph V} (hG : G.Connected) :
    span (ZMod 2) (road '' G.edgeSet) = sumZero V := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨f, -, rfl⟩
    induction f using Sym2.ind with
    | _ a b => exact road_mem a b
  · intro x hx
    obtain ⟨c⟩ := hG.nonempty
    have hx' : ∑ v, x v = 0 := hx
    have hsum : x = ∑ v, x v • (Pi.single v 1 + Pi.single c 1 : V → ZMod 2) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hx', zero_smul, add_zero]
      funext w
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine sum_mem fun v _ => smul_mem _ _ ?_
    obtain ⟨p⟩ := hG.preconnected v c
    rw [← sum_walk p]
    refine list_sum_mem fun y hy => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
    exact subset_span ⟨f, p.edges_subset_edgeSet hf, rfl⟩

theorem isBasisOfU {G : SimpleGraph V} (hG : G.IsTree) : IsBasisOfU G.edgeSet :=
  ⟨independent hG.isAcyclic, span_eq hG.connected⟩

theorem finrank_sumZero [Nonempty V] :
    Module.finrank (ZMod 2) (sumZero V) = Fintype.card V - 1 := by
  obtain ⟨T, -, hT⟩ := (connected_top (V := V)).exists_isTree_le
  have h := isBasisOfU hT
  have hc := hT.ncard_edgeSet_add_one
  have h1 := finrank_span_eq_card h.1
  rw [← Set.image_eq_range, h.2] at h1
  rw [h1, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [Nat.card_eq_fintype_card] at hc
  omega

/-- A set of edges whose vectors are a basis of `U` is the edge set of a tree. -/
theorem isTree_of_basis [Nonempty V] {S : Set (Sym2 V)} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (h : IsBasisOfU S) : (fromEdgeSet S).edgeSet = S ∧ (fromEdgeSet S).IsTree := by
  have hedge : (fromEdgeSet S).edgeSet = S := by
    rw [edgeSet_fromEdgeSet]
    ext f
    exact ⟨fun h => h.1, fun h => ⟨h, hS f h⟩⟩
  refine ⟨hedge, ⟨⟨fun c d => ?_⟩, ?_⟩⟩
  · -- the entries at the towns that are reached from `c` have the sum 0 on all of `U`
    have hle : sumZero V ≤ LinearMap.ker (total {v | (fromEdgeSet S).Reachable c v}) := by
      rw [← h.2, span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [← hedge] at hf
      induction f using Sym2.ind with
      | _ a b =>
        have hab : (fromEdgeSet S).Adj a b := hf
        exact total_road_eq_zero
          ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
    have h0 : total {v | (fromEdgeSet S).Reachable c v} (road s(c, d)) = 0 := hle (road_mem c d)
    by_contra hd
    rw [total_road,
      ite_eq_left (show c ∈ {v | (fromEdgeSet S).Reachable c v} from Reachable.refl c),
      ite_eq_right (show d ∉ {v | (fromEdgeSet S).Reachable c v} from hd)] at h0
    exact absurd h0 (by decide)
  · -- the edges of a cycle would give a relation
    intro a p hp
    have hsum : ∑ f ∈ p.edges.toFinset, road f = 0 := by
      rw [List.sum_toFinset _ hp.isTrail.edges_nodup, sum_walk, add_self]
    have hsub : ↑p.edges.toFinset ⊆ S := fun f hf =>
      hedge ▸ p.edges_subset_edgeSet (List.mem_toFinset.1 hf)
    have hli := linearIndepOn_finset_iff.1 (h.1.mono hsub) (fun _ => 1) (by simpa using hsum)
    have hne : p.edges ≠ [] := by
      intro h0
      have h3 := hp.three_le_length
      rw [← Walk.length_edges, h0] at h3
      simp at h3
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne
    exact one_ne_zero (hli f (List.mem_toFinset.2 hf))

/-- After the new edge `ab` and without the old edge `e`, the graph is a tree if and only if `e`
lies on the path from `a` to `b`. -/
theorem swap {G : SimpleGraph V} (hG : G.IsTree) {a b : V} (hab : a ≠ b) (hn : ¬ G.Adj a b)
    {e : Sym2 V} (he : e ∈ G.edgeSet) {p : G.Walk a b} (hp : p.IsPath) :
    ((G ⊔ edge a b).deleteEdges {e}).IsTree ↔ e ∈ p.edges := by
  have hadj : (G ⊔ edge a b).Adj b a := by
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨by simp, hab.symm⟩
  have hnew : s(b, a) ∉ p.edges := fun h => hn (p.adj_of_mem_edges h).symm
  have hne : s(b, a) ≠ e := by
    rintro rfl
    exact hn (show G.Adj b a from he).symm
  constructor
  · intro ht
    by_contra hep
    have hH : ∀ f ∈ p.edges, f ∈ ((G ⊔ edge a b).deleteEdges {e}).edgeSet := by
      intro f hf
      rw [edgeSet_deleteEdges]
      exact ⟨edgeSet_mono le_sup_left (p.edges_subset_edgeSet hf), fun h => hep (h ▸ hf)⟩
    have hadj' : ((G ⊔ edge a b).deleteEdges {e}).Adj b a := by
      rw [deleteEdges_adj]
      exact ⟨hadj, hne⟩
    refine ht.isAcyclic (Walk.cons hadj' (p.transfer _ hH)) ?_
    rw [Walk.cons_isCycle_iff, Walk.edges_transfer]
    exact ⟨hp.transfer hH, hnew⟩
  · intro hep
    have hcyc : (Walk.cons hadj (p.mapLe le_sup_left)).IsCycle := by
      rw [Walk.cons_isCycle_iff, Walk.edges_mapLe_eq_edges]
      exact ⟨hp.mapLe le_sup_left, hnew⟩
    have hconn : (G ⊔ edge a b).Connected := hG.connected.mono le_sup_left
    have hbr : ¬ (G ⊔ edge a b).IsBridge e := by
      intro h
      refine h.notMem_edges_of_isCycle hcyc ?_
      rw [Walk.edges_cons, Walk.edges_mapLe_eq_edges]
      exact List.mem_cons_of_mem _ hep
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn.preconnected.connected_deleteEdges_of_not_isBridge hbr, ?_⟩
    have hset : ((G ⊔ edge a b).deleteEdges {e}).edgeSet = insert s(a, b) (G.edgeSet \ {e}) := by
      rw [edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge_of_ne hab]
      ext f
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      have : f = s(a, b) → f ≠ e := by
        rintro rfl
        rw [Sym2.eq_swap]
        exact hne
      tauto
    have hnot : s(a, b) ∉ G.edgeSet \ {e} := fun h => hn h.1
    rw [Nat.card_coe_set_eq, hset, Set.ncard_insert_of_notMem hnot,
      Set.ncard_sdiff_singleton_add_one he]
    exact hG.ncard_edgeSet_add_one

/-- The claim `m7`, for every finite set `V` of towns that is not empty. -/
theorem certificate (V : Type*) [Fintype V] [Nonempty V] :
    -- the space `U` has dimension `n - 1`
    Module.finrank (ZMod 2) (sumZero V) = Fintype.card V - 1 ∧
    -- let `G` be a tree
    (∀ G : SimpleGraph V, G.IsTree →
      -- the vectors of its edges are a basis of `U`, and it has `n - 1` edges
      IsBasisOfU G.edgeSet ∧ G.edgeSet.ncard = Fintype.card V - 1 ∧
      -- let `a` and `b` be different and not adjacent: there is exactly one path from `a` to `b`,
      -- and the edges that can be removed after adding the edge `ab` are those on this path
      ∀ a b : V, a ≠ b → ¬ G.Adj a b → (∃! p : G.Walk a b, p.IsPath) ∧
        ∀ p : G.Walk a b, p.IsPath → ∀ e ∈ G.edgeSet,
          (((G ⊔ edge a b).deleteEdges {e}).IsTree ↔ e ∈ p.edges)) ∧
    -- a set of edges (each with two different ends) whose vectors are a basis of `U` is the edge
    -- set of a tree
    (∀ S : Set (Sym2 V), (∀ e ∈ S, ¬ e.IsDiag) → IsBasisOfU S →
      (fromEdgeSet S).edgeSet = S ∧ (fromEdgeSet S).IsTree) := by
  refine ⟨finrank_sumZero, fun G hG => ⟨isBasisOfU hG, ?_, fun a b hab hn => ?_⟩,
    fun S hS h => isTree_of_basis hS h⟩
  · have := hG.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at this
    omega
  · exact ⟨hG.existsUnique_path a b, fun p hp e he => swap hG hab hn he hp⟩

end Arche.Developments.ChangingPlaces.Claim7
