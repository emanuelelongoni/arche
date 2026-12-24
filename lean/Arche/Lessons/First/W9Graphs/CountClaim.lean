import Arche.Lessons.Graphs.Tree

/-!
# The number of edges alone does not make a tree

The vertices `1, 2, 3, 4` of the text are `0, 1, 2, 3` here.
-/

namespace Arche.Lessons.First.W9Graphs.CountClaim

open SimpleGraph Walk
open Arche.Lessons.Graphs

/-- comb.walks.false-count, the claim: a graph with `n ≥ 1` vertices and `n - 1` edges is a tree. -/
def Claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n → G.edgeSet.ncard = n - 1 → G.IsTree

/-- The triangle on the first three vertices, and a fourth vertex without neighbours. -/
def G : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ a ≠ 3 ∧ b ≠ 3
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ a ≠ 3 ∧ b ≠ 3))

/-- The edges are `12`, `23`, `31`. -/
theorem edges : G.edgeSet = {s(0, 1), s(1, 2), s(2, 0)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a b
    decide

theorem three_edges : G.edgeSet.ncard = 4 - 1 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- The closed walk `1, 2, 3, 1`. -/
def triangle : G.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 0) (by decide) .nil))

theorem triangle_cycle : triangle.IsCycle := by
  rw [triangle, cons_isCycle_iff]
  constructor
  · rw [isPath_def]; decide
  · decide

/-- No walk leads from the lonely point to another vertex. -/
theorem not_connected : ¬ G.Connected := by
  intro h
  obtain ⟨p⟩ := h.preconnected 3 0
  cases p with
  | cons e _ => exact e.2.1 rfl

theorem not_tree : ¬ G.IsTree := fun t => not_connected t.connected

/-- *Where the hope breaks.* One edge joins at most two components: without it there are at most
one more. -/
theorem joins_two {V : Type*} [Fintype V] {H : SimpleGraph V} {x y : V} (e : H.Adj x y) :
    Tree.c (H.deleteEdges {s(x, y)}) ≤ Tree.c H + 1 := by
  by_cases r : (H.deleteEdges {s(x, y)}).Reachable x y
  · exact ((Tree.deletion e).1 r).le.trans (Nat.le_succ _)
  · exact ((Tree.deletion e).2 r).le

/-- *Where the hope breaks.* If `n - 1` edges connect `n` vertices, no edge is wasted, that is,
no edge joins two vertices that are connected without it. -/
theorem none_wasted {V : Type*} [Fintype V] {H : SimpleGraph V} (conn : H.Connected)
    (m : H.edgeSet.ncard = Fintype.card V - 1) {x y : V} (e : H.Adj x y) :
    ¬ (H.deleteEdges {s(x, y)}).Reachable x y := by
  intro r
  have := conn.nonempty
  have pos := Fintype.card_pos (α := V)
  have same := (Tree.deletion e).1 r
  have one : Tree.c H = 1 := card_connectedComponent_eq_one_iff.mpr conn
  have low := (Tree.count (H.deleteEdges {s(x, y)})).1
  have less := Tree.fewer e
  omega

/-- The third edge `31` of the triangle joins two vertices that are connected already. -/
theorem third_wasted : (G.deleteEdges {s(2, 0)}).Reachable 2 0 := by
  have a : (G.deleteEdges {s(2, 0)}).Adj 2 1 := by rw [deleteEdges_adj]; simp [G]
  have b : (G.deleteEdges {s(2, 0)}).Adj 1 0 := by rw [deleteEdges_adj]; simp [G]
  exact a.reachable.trans b.reachable

/-- *What is true.* Any two of "connected", "without a cycle", "`n - 1` edges" imply the third. -/
theorem two_of_three {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    (H.Connected → H.IsAcyclic → H.edgeSet.ncard = Fintype.card V - 1) ∧
    (H.Connected → H.edgeSet.ncard = Fintype.card V - 1 → H.IsAcyclic) ∧
    (H.IsAcyclic → H.edgeSet.ncard = Fintype.card V - 1 → H.Connected) := by
  have t := Tree.equivalent H
  exact ⟨fun c a => (t.1.mp ⟨c, a⟩).2, fun c m => (t.1.mpr ⟨c, m⟩).isAcyclic,
    fun a m => (t.2.1.mpr ⟨a, m⟩).connected⟩

/-- A cycle needs three edges. -/
theorem cycle_needs_three {V : Type*} [Fintype V] {H : SimpleGraph V} {v : V} (c : H.Walk v v)
    (hc : c.IsCycle) : 3 ≤ H.edgeSet.ncard := by
  classical
  calc 3 ≤ c.length := hc.three_le_length
    _ = c.edges.toFinset.card := by
      rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, length_edges]
    _ = (c.edges.toFinset : Set (Sym2 V)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ H.edgeSet.ncard := Set.ncard_le_ncard
      (fun e he => c.edges_subset_edgeSet (by simpa using he)) (Set.toFinite _)

/-- *What is true.* For `1 ≤ n ≤ 3` the claim holds. -/
theorem small {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (hn : Fintype.card V ≤ 3) (m : H.edgeSet.ncard = Fintype.card V - 1) : H.IsTree := by
  have ac : H.IsAcyclic := fun v c hc => by
    have := cycle_needs_three c hc
    omega
  exact ⟨(two_of_three H).2.2 ac m, ac⟩

/-- comb.walks.false-count.witness. The triangle with a lonely point has four vertices and three
edges, a cycle, and is not connected; so the claim is false. -/
theorem refuted :
    (G.edgeSet = {s(0, 1), s(1, 2), s(2, 0)} ∧ G.edgeSet.ncard = 4 - 1 ∧
      triangle.IsCycle ∧ ¬ G.Connected ∧ ¬ G.IsTree) ∧ ¬ Claim :=
  ⟨⟨edges, three_edges, triangle_cycle, not_connected, not_tree⟩,
    fun h => not_tree (h 4 G (by norm_num) three_edges)⟩

/-- comb.walks.false-count.witness, with both remarks. -/
theorem witness :
    ((G.edgeSet = {s(0, 1), s(1, 2), s(2, 0)} ∧ G.edgeSet.ncard = 4 - 1 ∧
      triangle.IsCycle ∧ ¬ G.Connected ∧ ¬ G.IsTree) ∧ ¬ Claim) ∧
    ((∀ (n : ℕ) (H : SimpleGraph (Fin n)) (x y : Fin n), H.Adj x y →
        Tree.c (H.deleteEdges {s(x, y)}) ≤ Tree.c H + 1) ∧
      (∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.Connected → H.edgeSet.ncard = n - 1 →
        ∀ x y, H.Adj x y → ¬ (H.deleteEdges {s(x, y)}).Reachable x y) ∧
      (G.deleteEdges {s(2, 0)}).Reachable 2 0) ∧
    (∀ (n : ℕ) (H : SimpleGraph (Fin n)), 1 ≤ n →
      (H.Connected → H.IsAcyclic → H.edgeSet.ncard = n - 1) ∧
      (H.Connected → H.edgeSet.ncard = n - 1 → H.IsAcyclic) ∧
      (H.IsAcyclic → H.edgeSet.ncard = n - 1 → H.Connected) ∧
      (n ≤ 3 → H.edgeSet.ncard = n - 1 → H.IsTree)) := by
  refine ⟨refuted, ⟨fun n H x y e => joins_two e,
    fun n H c m x y e => none_wasted c (by simpa using m) e, third_wasted⟩, fun n H hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have t := two_of_three H
  have s := small H
  rw [Fintype.card_fin] at t s
  exact ⟨t.1, t.2.1, t.2.2, s⟩

end Arche.Lessons.First.W9Graphs.CountClaim
