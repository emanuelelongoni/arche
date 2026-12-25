import Arche.Lessons.Graphs.Tree

set_option autoImplicit false

open SimpleGraph

namespace Arche.Developments.HoldTogether.Claim1

/-!
# Draw the edges one after another

The order is a list `l` that contains every edge of `G` exactly once. After `i` steps the graph
`drawn l i` has the first `i` edges of the list, on all vertices of `G`.
-/

variable {V : Type*}

/-- The graph with the first `i` edges of the list `l`. -/
def drawn (l : List (Sym2 V)) (i : ℕ) : SimpleGraph V := fromEdgeSet {e | e ∈ l.take i}

/-- The two ends of `e` lie in the same component of `H`. -/
def SamePiece (H : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧ H.Reachable x y

/-- The edge `e` lies on a cycle of `H`. -/
def OnCycle (H : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ (v : V) (p : H.Walk v v), p.IsCycle ∧ e ∈ p.edges

/-- For an edge it does not matter which end is named first. -/
theorem samePiece_iff {H : SimpleGraph V} {x y : V} : SamePiece H s(x, y) ↔ H.Reachable x y := by
  constructor
  · rintro ⟨a, b, e, r⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [r, r.symm]
  · exact fun r => ⟨x, y, rfl, r⟩

/-- At its turn the edge `xy` is new, and without it one has the graph drawn before. -/
theorem step {l : List (Sym2 V)} (nd : l.Nodup) {i : ℕ} (hi : i < l.length) {x y : V}
    (e : l[i] = s(x, y)) (ne : x ≠ y) :
    (drawn l (i + 1)).Adj x y ∧ (drawn l (i + 1)).deleteEdges {s(x, y)} = drawn l i := by
  have take : l.take (i + 1) = l.take i ++ [s(x, y)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, e]; rfl
  have new : s(x, y) ∉ l.take i := by
    have := nd.sublist (List.take_sublist (i + 1) l)
    rw [take, List.nodup_append] at this
    exact fun m => this.2.2 _ m _ (by simp) rfl
  refine ⟨by simp [drawn, take, ne], ?_⟩
  ext a b
  simp only [drawn, take, deleteEdges_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, List.mem_append,
    List.mem_singleton, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h | h, n⟩, k⟩
    exacts [⟨h, n⟩, absurd h k]
  · rintro ⟨h, n⟩
    exact ⟨⟨.inl h, n⟩, fun k => new (k ▸ h)⟩

/-- m1. Let `G` have `n` vertices, `m` edges and `c` components, and let `l` be any order of its
edges. At the beginning there are `n` separate points, at the end there is `G`. The number of edges
that at their turn join two points of the same component is `m - n + c`. Such an edge lies on a cycle
of the graph drawn so far, itself included, and the others do not. -/
theorem certificate [Fintype V] (G : SimpleGraph V) (l : List (Sym2 V)) (nd : l.Nodup)
    (all : ∀ e, e ∈ l ↔ e ∈ G.edgeSet) :
    drawn l 0 = ⊥ ∧ drawn l l.length = G ∧
    (Nat.card {i : Fin l.length // SamePiece (drawn l i) l[i]} : ℤ) =
      G.edgeSet.ncard - Fintype.card V + Nat.card G.ConnectedComponent ∧
    ∀ i : Fin l.length, OnCycle (drawn l (i + 1)) l[i] ↔ SamePiece (drawn l i) l[i] := by
  classical
  have last : drawn l l.length = G := by
    simp only [drawn, List.take_length, all, Set.ofPred_mem_eq, fromEdgeSet_edgeSet]
  have first : drawn l 0 = ⊥ := by simp [drawn]
  have ends (i : ℕ) (hi : i < l.length) : ∃ x y, l[i] = s(x, y) ∧ x ≠ y := by
    have h := (all _).mp (List.getElem_mem hi)
    generalize l[i] = e at h
    induction e using Sym2.inductionOn with | _ x y => exact ⟨x, y, rfl, G.ne_of_adj h⟩
  refine ⟨first, last, ?_, ?_⟩
  · -- the number of components after `k` steps
    let Q (i : ℕ) : Prop := ∃ h : i < l.length, SamePiece (drawn l i) l[i]
    have count : ∀ k ≤ l.length, ((Finset.range k).filter Q).card + Fintype.card V =
        k + Nat.card (drawn l k).ConnectedComponent := by
      intro k
      induction k with
      | zero =>
        intro _
        have := (Lessons.Graphs.Tree.count (⊥ : SimpleGraph V)).2.mpr isAcyclic_bot
        simp only [edgeSet_bot, Set.ncard_empty, Lessons.Graphs.Tree.c] at this
        rw [first, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
        omega
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        obtain ⟨x, y, e, ne⟩ := ends k hk
        obtain ⟨adj, del⟩ := step nd hk e ne
        have d := Lessons.Graphs.Tree.deletion adj
        simp only [del, Lessons.Graphs.Tree.c] at d
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases r : (drawn l k).Reachable x y
        · have q : Q k := ⟨hk, by rw [e]; exact samePiece_iff.mpr r⟩
          have := d.1 r
          rw [ite_eq_left q, Finset.card_insert_of_notMem (by simp)]
          omega
        · have q : ¬ Q k := fun ⟨_, h⟩ => r (samePiece_iff.mp (e ▸ h))
          have := d.2 r
          rw [ite_eq_right q]
          omega
    have h := count l.length le_rfl
    rw [last] at h
    have len : G.edgeSet.ncard = l.length := by
      have : G.edgeSet = (l.toFinset : Set (Sym2 V)) := by ext e; simp [all]
      rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]
    have same : Nat.card {i : Fin l.length // SamePiece (drawn l i) l[i]} =
        ((Finset.range l.length).filter Q).card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr
        { toFun := fun i => ⟨i.1, by simpa [Q] using i.2⟩
          invFun := fun i => ⟨⟨i.1, (Finset.mem_filter.mp i.2).2.1⟩, by
            obtain ⟨_, h⟩ := (Finset.mem_filter.mp i.2).2; exact h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [same, len]
    omega
  · rintro ⟨i, hi⟩
    obtain ⟨x, y, e, ne⟩ := ends i hi
    obtain ⟨adj, del⟩ := step nd hi e ne
    simp only [Fin.getElem_fin, e]
    rw [samePiece_iff, ← del, reachable_deleteEdges_iff_exists_walk]
    constructor
    · rintro ⟨v, p, hp, m⟩
      have := (isBridge_iff_forall_cycle_notMem ((drawn l (i + 1)).mem_edgeSet.mpr adj)).not.mpr
        (fun h => h p hp m)
      rw [isBridge_iff, not_not, reachable_deleteEdges_iff_exists_walk] at this
      exact this
    · rw [← reachable_deleteEdges_iff_exists_walk]
      intro r
      by_contra none
      have : (drawn l (i + 1)).IsBridge s(x, y) :=
        (isBridge_iff_forall_cycle_notMem ((drawn l (i + 1)).mem_edgeSet.mpr adj)).mpr
          fun v p hp m => none ⟨v, p, hp, m⟩
      exact isBridge_iff.mp this r

end Arche.Developments.HoldTogether.Claim1
