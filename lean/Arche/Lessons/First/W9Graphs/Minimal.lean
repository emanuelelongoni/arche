import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# A tree is the least that connects and the most without a cycle

A cycle is Mathlib's `Walk.IsCycle`: a closed walk of length at least three whose vertices, apart
from the return to the start, are different. The vertex set may be infinite.
-/

namespace Arche.Lessons.First.W9Graphs.Minimal

open SimpleGraph Walk

variable {V : Type*} {G H : SimpleGraph V} {x y : V}

/-- Step 1. An edge `xy` lies on a cycle exactly if a walk leads from `x` to `y` without it. -/
theorem edge_on_cycle (e : H.Adj x y) :
    (∃ (v : V) (c : H.Walk v v), c.IsCycle ∧ s(x, y) ∈ c.edges) ↔
      ∃ p : H.Walk x y, s(x, y) ∉ p.edges := by
  classical
  constructor
  · -- `x` and `y` cut the cycle into two arcs; one is the edge, the other is the rest.
    rintro ⟨v, c, hc, hm⟩
    have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hm
    have hd : (c.rotate x hx).IsCycle := hc.rotate hx
    have hy : y ∈ (c.rotate x hx).support :=
      (c.rotate x hx).snd_mem_support_of_mem_edges ((c.rotate_edges x hx).perm.mem_iff.mpr hm)
    generalize c.rotate x hx = d at hd hy
    have nd : ((d.takeUntil y hy).edges ++ (d.dropUntil y hy).edges).Nodup := by
      rw [← edges_append, take_spec]
      exact hd.isTrail.edges_nodup
    by_cases first : s(x, y) ∈ (d.takeUntil y hy).edges
    · refine ⟨(d.dropUntil y hy).reverse, fun second => ?_⟩
      rw [edges_reverse, List.mem_reverse] at second
      exact List.disjoint_of_nodup_append nd first second
    · exact ⟨_, first⟩
  · -- Shorten the walk to a path and close it with the edge.
    rintro ⟨p, miss⟩
    refine ⟨y, .cons e.symm p.toPath, (cons_isCycle_iff ..).mpr ⟨p.toPath.isPath, ?_⟩, ?_⟩
    · rw [Sym2.eq_swap]
      exact fun m => miss (p.edges_toPath_subset_edges m)
    · simp [Sym2.eq_swap]

/-- Step 2, the replacement: if some walk from `x` to `y` survives the removal of the edge `xy`,
then every walk of `G` can be replaced by one without this edge. -/
theorem reroute (r : (G.deleteEdges {s(x, y)}).Walk x y) {a b : V} (w : G.Walk a b) :
    Nonempty ((G.deleteEdges {s(x, y)}).Walk a b) := by
  induction w with
  | nil => exact ⟨.nil⟩
  | @cons a d b h _ ih =>
    obtain ⟨q⟩ := ih
    by_cases same : s(a, d) = s(x, y)
    · rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨r.append q⟩
      · exact ⟨r.reverse.append q⟩
    · exact ⟨.cons (deleteEdges_adj.mpr ⟨h, same⟩) q⟩

/-- A walk of `G` without the edge `xy` is a walk of the graph without this edge. -/
theorem walk_without :
    Nonempty ((G.deleteEdges {s(x, y)}).Walk x y) ↔ ∃ p : G.Walk x y, s(x, y) ∉ p.edges :=
  reachable_deleteEdges_iff_exists_walk

/-- Step 2. Statements (a) and (b) are equivalent. -/
theorem tree_iff_remove :
    G.IsTree ↔ G.Connected ∧
      ∀ x y, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).Connected := by
  constructor
  · intro t
    refine ⟨t.connected, fun x y e still => ?_⟩
    obtain ⟨v, c, hc, _⟩ := (edge_on_cycle e).mpr (walk_without.mp (still.preconnected x y))
    exact t.isAcyclic c hc
  · rintro ⟨conn, least⟩
    refine ⟨conn, fun v c hc => ?_⟩
    -- Remove the first edge of the cycle.
    obtain ⟨y, e, hm⟩ : ∃ y, ∃ _ : G.Adj v y, s(v, y) ∈ c.edges := by
      cases c with
      | nil => simp at hc
      | cons e _ => exact ⟨_, e, by simp⟩
    obtain ⟨r⟩ := walk_without.mpr ((edge_on_cycle e).mp ⟨v, c, hc, hm⟩)
    have := conn.nonempty
    exact least v y e ⟨fun a b => (conn.preconnected a b).elim (reroute r)⟩

/-- Step 3, for one new edge: if `G` has no cycle and `x ≠ y` are not neighbours, then the new
edge `xy` creates a cycle exactly if a walk leads from `x` to `y` in `G`. -/
theorem new_edge (ac : G.IsAcyclic) (ne : x ≠ y) (na : ¬ G.Adj x y) :
    ¬ (G ⊔ edge x y).IsAcyclic ↔ Nonempty (G.Walk x y) := by
  have old {a b : V} (w : (G ⊔ edge x y).Walk a b) (miss : s(x, y) ∉ w.edges) :
      ∀ f ∈ w.edges, f ∈ G.edgeSet := by
    intro f hf
    have hn : f ≠ s(x, y) := fun h => miss (h ▸ hf)
    have := w.edges_subset_edgeSet hf
    induction f using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, sup_adj, edge_adj] at this
      rcases this with h | ⟨h, _⟩
      · exact h
      · exact absurd (Sym2.eq_iff.mpr (by tauto)) hn
  -- Every cycle of the new graph contains `xy`.
  have through (v : V) (c : (G ⊔ edge x y).Walk v v) (hc : c.IsCycle) : s(x, y) ∈ c.edges := by
    by_contra miss
    exact ac _ (hc.transfer (old c miss))
  have e : (G ⊔ edge x y).Adj x y := by simp [sup_adj, edge_adj, ne]
  have one := edge_on_cycle e
  constructor
  · intro cyc
    unfold IsAcyclic at cyc
    push Not at cyc
    obtain ⟨v, c, hc⟩ := cyc
    obtain ⟨p, miss⟩ := one.mp ⟨v, c, hc, through v c hc⟩
    exact ⟨p.transfer G (old p miss)⟩
  · rintro ⟨p⟩ ac'
    obtain ⟨v, c, hc, _⟩ := one.mpr ⟨p.mapLe le_sup_left, by
      rw [edges_mapLe_eq_edges]
      exact fun m => na (p.edges_subset_edgeSet m)⟩
    exact ac' c hc

/-- Step 3. Statements (a) and (c) are equivalent. -/
theorem tree_iff_add [Nonempty V] :
    G.IsTree ↔ G.IsAcyclic ∧
      ∀ x y, x ≠ y → ¬ G.Adj x y → ¬ (G ⊔ edge x y).IsAcyclic := by
  constructor
  · intro t
    exact ⟨t.isAcyclic, fun x y ne na =>
      (new_edge t.isAcyclic ne na).mpr (t.connected.preconnected x y)⟩
  · rintro ⟨ac, most⟩
    refine ⟨⟨fun x y => ?_⟩, ac⟩
    by_cases eq : x = y
    · exact eq ▸ ⟨.nil⟩
    by_cases a : G.Adj x y
    · exact ⟨.cons a .nil⟩
    · exact (new_edge ac eq a).mp (most x y eq a)

/-- comb.walks.minimal.proof. For a graph with at least one vertex: (a) is equivalent to (b), and
(a) is equivalent to (c). -/
theorem minimal [Nonempty V] (G : SimpleGraph V) :
    (G.IsTree ↔ G.Connected ∧
      ∀ x y, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).Connected) ∧
    (G.IsTree ↔ G.IsAcyclic ∧
      ∀ x y, x ≠ y → ¬ G.Adj x y → ¬ (G ⊔ edge x y).IsAcyclic) :=
  ⟨tree_iff_remove, tree_iff_add⟩

end Arche.Lessons.First.W9Graphs.Minimal
