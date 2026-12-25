import Arche.Lessons.First.W9Graphs.Minimal
import Arche.Lessons.Graphs.Tree

set_option autoImplicit false

open SimpleGraph Finset

namespace Arche.Drills.Items.HoldTogether

/-!
Certificates for the drills of `library/drills/dev.comb.graphs.trees.hold-together.yaml`.

A graph is a `SimpleGraph`, a tree is Mathlib's `SimpleGraph.IsTree` (connected and without cycles),
and `G.deleteEdges S` is `G` without the edges in `S`.
-/

/-! ### Tools for examples -/

/-- A graph is connected if every vertex other than `o` has a neighbour of smaller rank. -/
theorem connected_of_rank {V : Type*} {G : SimpleGraph V} (r : V → ℕ) (o : V)
    (down : ∀ x, x ≠ o → ∃ y, G.Adj x y ∧ r y < r x) : G.Connected := by
  have all : ∀ n x, r x = n → G.Reachable x o := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro x rfl
      by_cases h : x = o
      · rw [h]
      · obtain ⟨y, adj, less⟩ := down x h
        exact adj.reachable.trans (ih _ less y rfl)
  have := Nonempty.intro o
  exact ⟨fun x y => (all _ x rfl).trans (all _ y rfl).symm⟩

/-- A graph is not connected if two vertices get different values from a function that has the same
value at neighbours. -/
theorem not_connected_of {V : Type*} {G : SimpleGraph V} (f : V → Bool)
    (same : ∀ a b, G.Adj a b → f a = f b) {x y : V} (ne : f x ≠ f y) : ¬ G.Connected :=
  fun h => ne (Lessons.Graphs.Tree.along f same (h.preconnected x y))

/-- The number of edges of a tree, as a number of a set. -/
theorem tree_edges {V : Type*} [Fintype V] {T : SimpleGraph V} (t : T.IsTree) :
    T.edgeSet.ncard + 1 = Fintype.card V := by
  rw [t.ncard_edgeSet_add_one, Nat.card_eq_fintype_card]

/-- Without the edges of `S`, that many edges are missing. -/
theorem removed {V : Type*} [Fintype V] (G : SimpleGraph V) {S : Set (Sym2 V)}
    (hS : S ⊆ G.edgeSet) : (G.deleteEdges S).edgeSet.ncard + S.ncard = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_add_ncard_of_subset hS (Set.toFinite _)

/-! ### Can it be missed? -/

/-- The graph with the vertices `1, …, 7` and the edges `12, 23, 31, 34, 45, 56, 64, 67`. -/
def seven : SimpleGraph (Icc 1 7 : Finset ℕ) :=
  fromRel fun a b => (a.1, b.1) ∈ [(1, 2), (2, 3), (3, 1), (3, 4), (4, 5), (5, 6), (6, 4), (6, 7)]

instance : DecidableRel seven.Adj := fun a b => by unfold seven; infer_instance

/-- The vertex with the number `i`. -/
abbrev v (i : ℕ) (h : i ∈ Icc 1 7 := by decide) : (Icc 1 7 : Finset ℕ) := ⟨i, h⟩

/-- Drill `dev.comb.graphs.trees.hold-together/which-can-go`. The graph is connected. It remains
connected without the edge `12` and without the edge `45`, and it does not without `34` and without `67`.
The edge `12` lies on the cycle `1, 2, 3, 1` and `45` on the cycle `4, 5, 6, 4`; without `34` no walk
leads from `3` to `4`, and `6` is the only neighbour of `7`. -/
theorem which_can_go :
    seven.Connected ∧
    (seven.deleteEdges {s(v 1, v 2)}).Connected ∧
    ¬ (seven.deleteEdges {s(v 3, v 4)}).Connected ∧
    (seven.deleteEdges {s(v 4, v 5)}).Connected ∧
    ¬ (seven.deleteEdges {s(v 6, v 7)}).Connected ∧
    -- the explanation
    (∃ c : seven.Walk (v 1) (v 1), c.IsCycle ∧ c.support = [v 1, v 2, v 3, v 1]) ∧
    (∃ c : seven.Walk (v 4) (v 4), c.IsCycle ∧ c.support = [v 4, v 5, v 6, v 4]) ∧
    (∀ x y, x.1 ≤ 3 → 4 ≤ y.1 → (seven.Adj x y ↔ x = v 3 ∧ y = v 4)) ∧
    (∀ x, seven.Adj (v 7) x ↔ x = v 6) := by
  refine ⟨connected_of_rank (fun x => x.1) (v 1) (by decide +kernel),
    connected_of_rank (fun x => if x.1 = 3 then 0 else x.1) (v 3) (by decide +kernel),
    not_connected_of (fun x => decide (x.1 ≤ 3)) (by decide +kernel) (x := v 3) (y := v 4) (by decide),
    connected_of_rank (fun x => if x.1 = 5 then 7 else x.1) (v 1) (by decide +kernel),
    not_connected_of (fun x => decide (x.1 ≤ 6)) (by decide +kernel) (x := v 6) (y := v 7) (by decide),
    ?_, ?_, by decide +kernel, by decide +kernel⟩
  · have a : seven.Adj (v 1) (v 2) := by decide +kernel
    have b : seven.Adj (v 2) (v 3) := by decide +kernel
    have c : seven.Adj (v 3) (v 1) := by decide +kernel
    exact ⟨.cons a (.cons b (.cons c .nil)), by
      rw [Walk.cons_isCycle_iff]; simp [Walk.cons_isPath_iff], rfl⟩
  · have a : seven.Adj (v 4) (v 5) := by decide +kernel
    have b : seven.Adj (v 5) (v 6) := by decide +kernel
    have c : seven.Adj (v 6) (v 4) := by decide +kernel
    exact ⟨.cons a (.cons b (.cons c .nil)), by
      rw [Walk.cons_isCycle_iff]; simp [Walk.cons_isPath_iff], rfl⟩

/-- One step: a piece with `a` rows and `b` squares in each row is broken along a straight line between
squares, between two rows or between two columns. The other pieces stay as they are. -/
inductive Step : Multiset (ℕ × ℕ) → Multiset (ℕ × ℕ) → Prop
  | rows (a a' b : ℕ) (rest : Multiset (ℕ × ℕ)) : 0 < a → 0 < a' →
      Step ((a + a', b) ::ₘ rest) ((a, b) ::ₘ (a', b) ::ₘ rest)
  | columns (a b b' : ℕ) (rest : Multiset (ℕ × ℕ)) : 0 < b → 0 < b' →
      Step ((a, b + b') ::ₘ rest) ((a, b) ::ₘ (a, b') ::ₘ rest)

/-- `Steps n s t`: some `n` steps lead from the pieces `s` to the pieces `t`. -/
inductive Steps : ℕ → Multiset (ℕ × ℕ) → Multiset (ℕ × ℕ) → Prop
  | none (s) : Steps 0 s s
  | more {n s t u} : Step s t → Steps n t u → Steps (n + 1) s u

theorem Step.card {s t : Multiset (ℕ × ℕ)} (h : Step s t) : t.card = s.card + 1 := by
  cases h <;> simp

theorem Steps.card {n : ℕ} {s t : Multiset (ℕ × ℕ)} (h : Steps n s t) : t.card = s.card + n := by
  induction h with
  | none => rfl
  | more h _ ih => rw [ih, h.card]; omega

/-- The number of squares in all pieces. -/
def squares (s : Multiset (ℕ × ℕ)) : ℕ := (s.map fun p => p.1 * p.2).sum

theorem Step.squares {s t : Multiset (ℕ × ℕ)} (h : Step s t) : squares t = squares s := by
  cases h <;> simp [HoldTogether.squares] <;> ring

/-- Every piece has at least one row and one column. -/
def Real (s : Multiset (ℕ × ℕ)) : Prop := ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2

theorem Step.real {s t : Multiset (ℕ × ℕ)} (h : Step s t) (r : Real s) : Real t := by
  cases h with
  | rows a a' b rest ha ha' =>
    have := r _ (Multiset.mem_cons_self _ _)
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact ⟨ha, this.2⟩
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact ⟨ha', this.2⟩
    · exact r p (Multiset.mem_cons_of_mem hp)
  | columns a b b' rest hb hb' =>
    have := r _ (Multiset.mem_cons_self _ _)
    intro p hp
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact ⟨this.1, hb⟩
    rcases Multiset.mem_cons.mp hp with rfl | hp
    · exact ⟨this.1, hb'⟩
    · exact r p (Multiset.mem_cons_of_mem hp)

theorem card_le_squares {s : Multiset (ℕ × ℕ)} (r : Real s) : s.card ≤ squares s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have h := r p (Multiset.mem_cons_self _ _)
    have := ih fun q hq => r q (Multiset.mem_cons_of_mem hq)
    have := Nat.mul_pos h.1 h.2
    simp only [squares, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
    omega

/-- However one has begun, one can go on until there are only single squares. -/
theorem finish (n : ℕ) : ∀ s, Real s → squares s - s.card = n →
    ∃ k, Steps k s (Multiset.replicate (squares s) (1, 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s r hn
    by_cases one : ∀ p ∈ s, p = (1, 1)
    · have e := Multiset.eq_replicate_card.mpr one
      have : squares s = s.card := by
        conv_lhs => rw [e]
        simp [squares]
      rw [this, ← e]
      exact ⟨0, .none s⟩
    · push Not at one
      obtain ⟨⟨a, b⟩, hp, ne⟩ := one
      obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem hp
      have pos := r _ hp
      simp only at pos
      obtain ⟨t, st⟩ : ∃ t, Step ((a, b) ::ₘ rest) t := by
        by_cases ha : a = 1
        · have hb : b ≠ 1 := fun hb => ne (by rw [ha, hb])
          obtain ⟨c, rfl⟩ : ∃ c, b = 1 + c := ⟨b - 1, by omega⟩
          exact ⟨_, .columns a 1 c rest one_pos (by omega)⟩
        · obtain ⟨c, rfl⟩ : ∃ c, a = 1 + c := ⟨a - 1, by omega⟩
          exact ⟨_, .rows 1 c b rest one_pos (by omega)⟩
      have h1 := st.card
      have h2 := st.squares
      have h3 := card_le_squares (st.real r)
      obtain ⟨k, hk⟩ := ih _ (by omega) t (st.real r) rfl
      rw [h2] at hk
      exact ⟨k + 1, .more st hk⟩

/-- Drill `dev.comb.graphs.trees.hold-together/chocolate`. Whenever `n` steps lead from the bar with
`4` rows of `6` squares to `24` single squares, `n = 23`; and after every beginning one can go on to
`24` single squares, so there is such a way. Each step makes one more piece. In the same way a new edge
between two components of a finite graph makes one component less. -/
theorem chocolate :
    (∀ n, Steps n {(4, 6)} (Multiset.replicate 24 (1, 1)) → n = 23) ∧
    (∀ m s, Steps m {(4, 6)} s → ∃ k, Steps k s (Multiset.replicate 24 (1, 1))) ∧
    (∀ s t, Step s t → t.card = s.card + 1) ∧
    (∀ {V : Type*} [Finite V] (G : SimpleGraph V) (x y : V), ¬ G.Reachable x y →
      Nat.card (G ⊔ edge x y).ConnectedComponent + 1 = Nat.card G.ConnectedComponent) := by
  refine ⟨fun n h => ?_, fun m s h => ?_, fun s t h => h.card, fun {V} _ G x y h => ?_⟩
  · have := h.card
    simp at this
    omega
  · have keep : ∀ {m s t}, Steps m s t → Real s → Real t ∧ squares t = squares s := by
      intro m s t h
      induction h with
      | none => exact fun r => ⟨r, rfl⟩
      | more st _ ih =>
        intro r
        obtain ⟨h1, h2⟩ := ih (st.real r)
        exact ⟨h1, h2.trans st.squares⟩
    obtain ⟨r, e⟩ := keep h (by intro p hp; rw [Multiset.mem_singleton.mp hp]; decide)
    have e' : squares s = 24 := by rw [e]; rfl
    have := finish _ s r rfl
    rwa [e'] at this
  · have := Fintype.ofFinite V
    have ne : x ≠ y := fun e => h (e ▸ .rfl)
    have na : ¬ G.Adj x y := fun a => h a.reachable
    have adj : (G ⊔ edge x y).Adj x y := by simp [sup_adj, edge_adj, ne]
    have back : (G ⊔ edge x y).deleteEdges {s(x, y)} = G := by
      ext a b
      simp only [deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · tauto
      · refine fun k => ⟨.inl k, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [na k, na k.symm]
    have := (Lessons.Graphs.Tree.deletion adj).2
    simp only [back] at this
    exact (this h).symm

/-! ### Pieces, points and lines -/

/-- Drill `dev.comb.graphs.trees.hold-together/how-many-superfluous`. In a connected graph with `20`
vertices and `26` edges, `7` is the greatest number of edges that can be removed so that the rest is
connected, and then `19` edges are left. If the rest is connected, it was connected all the time, in
whatever order the edges were removed. Whoever goes on until no further edge can be removed has removed
exactly `7`, and a tree is left. Such graphs exist. -/
theorem how_many_superfluous :
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected → Fintype.card V = 20 →
      G.edgeSet.ncard = 26 →
      IsGreatest {r | ∃ S ⊆ G.edgeSet, S.ncard = r ∧ (G.deleteEdges S).Connected} 7 ∧
      (∀ S ⊆ G.edgeSet, S.ncard = 7 → (G.deleteEdges S).edgeSet.ncard = 19) ∧
      (∀ S S', S' ⊆ S → (G.deleteEdges S).Connected → (G.deleteEdges S').Connected) ∧
      ∀ S ⊆ G.edgeSet, (G.deleteEdges S).Connected →
        (∀ e ∈ G.edgeSet \ S, ¬ (G.deleteEdges (insert e S)).Connected) →
        S.ncard = 7 ∧ (G.deleteEdges S).IsTree) ∧
    ∃ G : SimpleGraph (Fin 20), G.Connected ∧ G.edgeSet.ncard = 26 := by
  constructor
  · intro V _ G conn n m
    refine ⟨⟨?_, ?_⟩, fun S hS h => by have := removed G hS; omega, fun S S' h c => ?_, ?_⟩
    · obtain ⟨T, le, t⟩ := conn.exists_isTree_le
      have sub : G.edgeSet \ T.edgeSet ⊆ G.edgeSet := Set.sdiff_subset
      have rest : G.deleteEdges (G.edgeSet \ T.edgeSet) = T := by
        ext a b
        simp only [deleteEdges_adj, Set.mem_sdiff, mem_edgeSet]
        exact ⟨fun h => by tauto, fun h => ⟨le h, fun g => g.2 h⟩⟩
      have := removed G sub
      rw [rest] at this
      have := tree_edges t
      exact ⟨_, sub, by omega, by rw [rest]; exact t.connected⟩
    · rintro r ⟨S, hS, rfl, c⟩
      have := removed G hS
      have := c.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at this
      omega
    · exact c.mono (deleteEdges_anti h)
    · intro S hS c stop
      have t : (G.deleteEdges S).IsTree :=
        Lessons.First.W9Graphs.Minimal.tree_iff_remove.mpr ⟨c, fun x y a => by
          rw [deleteEdges_deleteEdges, Set.union_singleton]
          exact stop _ ⟨(deleteEdges_adj.mp a).1, (deleteEdges_adj.mp a).2⟩⟩
      have := removed G hS
      have := tree_edges t
      exact ⟨by omega, t⟩
  · obtain ⟨T, -, t⟩ := (connected_top (V := Fin 20)).exists_isTree_le
    have h1 := tree_edges t
    have h2 : (⊤ : SimpleGraph (Fin 20)).edgeSet.ncard = 190 := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
      rfl
    rw [Fintype.card_fin] at h1
    obtain ⟨E, sub, sub', size⟩ := Set.exists_subsuperset_card_eq
      (edgeSet_subset_edgeSet.mpr (le_top (a := T))) (n := 26) (by omega) (by omega)
    have edges : (fromEdgeSet E).edgeSet = E := by
      rw [edgeSet_fromEdgeSet]
      exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he d =>
        (⊤ : SimpleGraph (Fin 20)).not_isDiag_of_mem_edgeSet (sub' he) d)
    exact ⟨fromEdgeSet E, t.connected.mono (edgeSet_subset_edgeSet.mp (by rwa [edges])),
      by rw [edges, size]⟩

/-- Drill `dev.comb.graphs.trees.hold-together/pieces-without-a-cycle`. A graph with `15` vertices,
`11` edges and no cycle has `4` components, and `3` is the least number of new edges that make it
connected. Such graphs exist. -/
theorem pieces_without_a_cycle :
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V), Fintype.card V = 15 → G.edgeSet.ncard = 11 →
      G.IsAcyclic →
      Nat.card G.ConnectedComponent = 4 ∧
      IsLeast {r | ∃ S ⊆ Gᶜ.edgeSet, S.ncard = r ∧ (G ⊔ fromEdgeSet S).Connected} 3) ∧
    ∃ G : SimpleGraph (Fin 15), G.edgeSet.ncard = 11 ∧ G.IsAcyclic := by
  constructor
  · intro V _ G n m ac
    have := ac.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_eq_fintype_card (α := V)] at this
    refine ⟨by omega, ?_, ?_⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨T, le, -, t⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top ac
      have h1 := tree_edges t
      have h2 := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_subset_edgeSet.mpr le) (Set.toFinite _)
      refine ⟨T.edgeSet \ G.edgeSet, ?_, by omega, ?_⟩
      · intro e
        induction e using Sym2.inductionOn with | _ a b =>
        exact fun h => (compl_adj ..).mpr ⟨T.ne_of_adj h.1, h.2⟩
      · refine t.connected.mono fun a b h => ?_
        rw [sup_adj, fromEdgeSet_adj]
        by_cases g : G.Adj a b
        · exact .inl g
        · exact .inr ⟨⟨h, g⟩, h.ne⟩
    · rintro r ⟨S, -, rfl, c⟩
      have h1 := c.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, edgeSet_sup, edgeSet_fromEdgeSet] at h1
      have h2 := Set.ncard_union_le G.edgeSet (S \ Sym2.diagSet)
      have h3 := Set.ncard_le_ncard (Set.sdiff_subset (s := S) (t := Sym2.diagSet)) (Set.toFinite _)
      omega
  · obtain ⟨T, -, t⟩ := (connected_top (V := Fin 15)).exists_isTree_le
    have h1 := tree_edges t
    rw [Fintype.card_fin] at h1
    obtain ⟨E, sub, size⟩ := Set.exists_subset_card_eq (s := T.edgeSet) (n := 11) (by omega)
    have edges : (fromEdgeSet E).edgeSet = E := by
      rw [edgeSet_fromEdgeSet]
      exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he d =>
        T.not_isDiag_of_mem_edgeSet (sub he) d)
    exact ⟨fromEdgeSet E, by rw [edges, size],
      t.isAcyclic.anti (edgeSet_subset_edgeSet.mp (by rwa [edges]))⟩

/-- A triangle `0, 1, 2` and the separate point `3`. -/
def triangleAndPoint : SimpleGraph (Fin 4) := fromRel fun a b => a ≠ 3 ∧ b ≠ 3

instance : DecidableRel triangleAndPoint.Adj := fun a b => by
  unfold triangleAndPoint; infer_instance

/-- Without a cycle there are at most `n - 1` edges. -/
theorem few {V : Type*} [Fintype V] (G : SimpleGraph V) (n : 3 ≤ Fintype.card V)
    (ac : G.IsAcyclic) : G.edgeSet.ncard ≤ Fintype.card V - 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have := ac.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at this
  omega

/-- Drill `dev.comb.graphs.trees.hold-together/tree-or-not`. For every graph with `n ≥ 3` vertices the
facts in the lines 0 and 3 make sure that it is a tree. Lines 1 and 2 do not: a triangle with a separate
point has `4` vertices and `3` edges, and `n ≥ 2` points without edges have no cycle and are no tree. For the explanation:
a tree has all three properties, no cycle and `n - 1` edges give a tree, and without a cycle there are at
most `n - 1` edges. -/
theorem tree_or_not :
    -- lines 0 and 3
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
      (G.Connected → G.edgeSet.ncard = Fintype.card V - 1 → G.IsTree) ∧
      (G.IsAcyclic → Fintype.card V - 1 ≤ G.edgeSet.ncard → G.IsTree)) ∧
    -- line 1
    (triangleAndPoint.edgeSet.ncard = Fintype.card (Fin 4) - 1 ∧ ¬ triangleAndPoint.IsTree) ∧
    -- line 2
    (∀ n, 2 ≤ n → (⊥ : SimpleGraph (Fin n)).IsAcyclic ∧ ¬ (⊥ : SimpleGraph (Fin n)).IsTree) ∧
    -- the explanation
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V), 3 ≤ Fintype.card V →
      (G.IsTree → G.Connected ∧ G.IsAcyclic ∧ G.edgeSet.ncard = Fintype.card V - 1) ∧
      (G.IsAcyclic → G.edgeSet.ncard = Fintype.card V - 1 → G.IsTree) ∧
      (G.IsAcyclic → G.edgeSet.ncard ≤ Fintype.card V - 1)) := by
  refine ⟨fun {V} _ G n => ?_, ⟨?_, fun t => ?_⟩, fun n hn => ⟨isAcyclic_bot, fun t => ?_⟩, fun {V} _ G n => ?_⟩
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have eq := Lessons.Graphs.Tree.equivalent G
    exact ⟨fun c m => eq.1.mpr ⟨c, m⟩, fun ac m => eq.2.1.mpr ⟨ac, le_antisymm (few G n ac) m⟩⟩
  · rw [← coe_edgeFinset, Set.ncard_coe_finset]
    decide +kernel
  · exact not_connected_of (fun x => decide (x = 3)) (by decide +kernel) (x := 0) (y := 3) (by decide)
      t.connected
  · exact not_connected_of (fun x => decide (x.1 = 0)) (by simp) (x := ⟨0, by omega⟩)
      (y := ⟨1, by omega⟩) (by simp) t.connected
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have eq := Lessons.Graphs.Tree.equivalent G
    exact ⟨fun t => ⟨t.connected, t.isAcyclic, (eq.1.mp t).2⟩, fun ac m => eq.2.1.mpr ⟨ac, m⟩, few G n⟩

/-! ### Degrees in a tree -/

/-- A tree as in the last drill: `0` has the neighbours `1, 2, 3, 4`, and `1` and `2` have two more
each. -/
def nine : SimpleGraph (Fin 9) :=
  fromRel fun a b => (a, b) ∈ [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8)]

instance : DecidableRel nine.Adj := fun a b => by unfold nine; infer_instance

/-- Drill `dev.comb.graphs.trees.hold-together/degrees-of-a-tree`. A tree in which one vertex has degree
`4`, two have degree `3` and all others have degree `1` has `6` vertices of degree `1` and `9` vertices.
Such a tree exists. -/
theorem degrees_of_a_tree :
    (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsTree →
      #{x | G.degree x = 4} = 1 → #{x | G.degree x = 3} = 2 →
      (∀ x, G.degree x ≠ 4 → G.degree x ≠ 3 → G.degree x = 1) →
      #{x | G.degree x = 1} = 6 ∧ Fintype.card V = 9) ∧
    (nine.IsTree ∧ #{x | nine.degree x = 4} = 1 ∧ #{x | nine.degree x = 3} = 2 ∧
      ∀ x, nine.degree x ≠ 4 → nine.degree x ≠ 3 → nine.degree x = 1) := by
  refine ⟨fun {V} _ G _ t four three rest => ?_, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · classical
    have m := t.card_edgeFinset
    have d := G.sum_degrees_eq_twice_card_edges
    have points : Fintype.card V = #{x | G.degree x = 4} + #{x | G.degree x = 3} +
        #{x | G.degree x = 1} := by
      rw [← card_univ, card_eq_sum_ones]
      simp only [card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have := rest x
      split_ifs <;> omega
    have ends : ∑ x, G.degree x = 4 * #{x | G.degree x = 4} + 3 * #{x | G.degree x = 3} +
        #{x | G.degree x = 1} := by
      simp only [card_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have := rest x
      split_ifs <;> omega
    omega
  · have : Nonempty (Fin 9) := ⟨0⟩
    refine (Lessons.Graphs.Tree.equivalent nine).1.mpr
      ⟨connected_of_rank (fun x => x.1) 0 (by decide +kernel), ?_⟩
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    decide +kernel

end Arche.Drills.Items.HoldTogether
