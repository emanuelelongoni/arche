import Arche.Lessons.Next.N8Sizes.Comparable
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! `set.choice.spanning-tree.proof`: the first station on the way to the capital. The graphs may be
infinite; walks and cycles are finite. -/

namespace Arche.Lessons.Next.N8Choice.SpanningTree

open SimpleGraph N8Sizes.Comparable

universe u

/-- (b) Every connected graph (with at least one vertex) has a spanning tree: a connected graph
without cycles that has the same vertices and some of the edges. -/
def SpanningTrees : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), G.Connected → ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree

/-! ### Step 1: from trees to choices -/

/-- The capital, a town for every `i`, and a station `(i, x)` for every `x ∈ X i`. -/
inductive Place {I U : Type u} (X : I → Set U) : Type u
  | capital : Place X
  | town (i : I) : Place X
  | station (i : I) (x : X i) : Place X

variable {I U : Type u} {X : I → Set U}

/-- The lines go from each station to its town and to the capital. -/
def lines (X : I → Set U) : SimpleGraph (Place X) :=
  SimpleGraph.fromRel fun p q => match p, q with
    | .station i _, .town j => i = j
    | .station _ _, .capital => True
    | _, _ => False

lemma line_town (i : I) (x : X i) : (lines X).Adj (.town i) (.station i x) := by
  simp [lines]

lemma line_capital (i : I) (x : X i) : (lines X).Adj (.station i x) .capital := by
  simp [lines]

/-- The neighbours of a town are its stations. -/
lemma of_line_town {i : I} {p : Place X} (h : (lines X).Adj (.town i) p) :
    ∃ x, p = .station i x := by
  rcases p with _ | j | ⟨j, x⟩
  · simp [lines] at h
  · simp [lines] at h
  · obtain rfl : j = i := by simpa [lines] using h
    exact ⟨x, rfl⟩

/-- As no `X i` is empty, every vertex is connected with the capital. -/
lemma lines_connected (hX : ∀ i, (X i).Nonempty) : (lines X).Connected := by
  have reach : ∀ p, (lines X).Reachable p .capital := by
    rintro (_ | i | ⟨i, x⟩)
    · exact .rfl
    · obtain ⟨x, hx⟩ := hX i
      exact (line_town i ⟨x, hx⟩).reachable.trans (line_capital i ⟨x, hx⟩).reachable
    · exact (line_capital i x).reachable
  have : Nonempty (Place X) := ⟨.capital⟩
  exact ⟨fun p q => (reach p).trans (reach q).symm⟩

/-- Step 1. In the spanning tree exactly one path leads from the town `i` to the capital, and its first
vertex after the town is a station `(i, x)`. -/
theorem choice_of_trees (h : SpanningTrees.{u}) : Choice.{u} := by
  intro I U X hX
  obtain ⟨T, le, tree⟩ := h _ (lines X) (lines_connected hX)
  have first : ∀ i, ∃! x : X i, ∃ p : T.Walk (.town i) .capital, p.IsPath ∧ p.snd = .station i x := by
    intro i
    obtain ⟨p, hp⟩ := tree.connected.exists_isPath (.town i) .capital
    have hn : ¬ p.Nil := Walk.not_nil_of_ne (by simp)
    obtain ⟨x, hx⟩ := of_line_town (le (p.adj_snd hn))
    refine ⟨x, ⟨p, hp, hx⟩, ?_⟩
    rintro y ⟨q, hq, hy⟩
    -- two different paths would give a cycle
    have same : (⟨q, hq⟩ : T.Path _ _) = ⟨p, hp⟩ := (tree.isAcyclic.subsingleton_path _ _).elim _ _
    obtain rfl : q = p := congrArg Subtype.val same
    rw [hx] at hy
    simpa using hy.symm
  exact ⟨fun i => (first i).choose.1, fun i => (first i).choose.2⟩

/-! ### Step 2: from choices to trees -/

variable {V : Type u} {G : SimpleGraph V}

/-- A set of edges of `G` that contains no cycle. -/
def NoCycle (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic

lemma empty_noCycle (G : SimpleGraph V) : NoCycle G ∅ :=
  ⟨Set.empty_subset _, by simp⟩

/-- Finitely many edges in the union of a chain lie in one set of the chain. -/
lemma in_one_member {c : Set (Set (Sym2 V))} (hc : IsChain (· ⊆ ·) c) (ne : c.Nonempty)
    (l : List (Sym2 V)) (hl : ∀ e ∈ l, e ∈ ⋃₀ c) : ∃ F ∈ c, ∀ e ∈ l, e ∈ F := by
  induction l with
  | nil =>
    obtain ⟨F, hF⟩ := ne
    exact ⟨F, hF, by simp⟩
  | cons e l ih =>
    obtain ⟨F, hF, h1⟩ := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    obtain ⟨F', hF', h2⟩ := hl e List.mem_cons_self
    rcases hc.total hF hF' with hs | hs
    · exact ⟨F', hF', List.forall_mem_cons.mpr ⟨h2, fun e he => hs (h1 e he)⟩⟩
    · exact ⟨F, hF, List.forall_mem_cons.mpr ⟨hs h2, h1⟩⟩

/-- The union of a chain of sets without cycles has no cycle. -/
lemma union_noCycle {c : Set (Set (Sym2 V))} (hc : IsChain (· ⊆ ·) c)
    (h : ∀ F ∈ c, NoCycle G F) : NoCycle G (⋃₀ c) := by
  refine ⟨Set.sUnion_subset fun F hF => (h F hF).1, fun v p hp => ?_⟩
  have edges : ∀ e ∈ p.edges, e ∈ ⋃₀ c ∧ ¬ e.IsDiag := fun e he => by
    simpa using p.edges_subset_edgeSet he
  have ne : c.Nonempty := by
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges (by simpa using hp.not_nil)
    obtain ⟨F, hF, -⟩ := (edges e he).1
    exact ⟨F, hF⟩
  obtain ⟨F, hF, all⟩ := in_one_member hc ne p.edges fun e he => (edges e he).1
  have in_F : ∀ e ∈ p.edges, e ∈ (fromEdgeSet F).edgeSet := fun e he => by
    simpa using ⟨all e he, (edges e he).2⟩
  exact (h F hF).2 _ (hp.transfer in_F)

/-- Zorn's lemma gives a set of edges without cycles that is contained in no other. -/
lemma exists_maximal (zorn : Zorn.{u}) (G : SimpleGraph V) :
    ∃ F, NoCycle G F ∧ ∀ F', NoCycle G F' → F ⊆ F' → F' = F := by
  have : Nonempty {F // NoCycle G F} := ⟨⟨∅, empty_noCycle G⟩⟩
  obtain ⟨m, hm⟩ := zorn {F // NoCycle G F} (by
    intro c hc
    have hc' : IsChain (· ⊆ ·) (Subtype.val '' c) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hc ha hb (fun e => hab (congrArg _ e))
    refine ⟨⟨⋃₀ (Subtype.val '' c), union_noCycle hc' ?_⟩, fun a ha => ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact a.2
    · exact Set.subset_sUnion_of_mem (Set.mem_image_of_mem _ ha))
  exact ⟨m.1, m.2, fun F' h' hs => congrArg Subtype.val (hm ⟨F', h'⟩ hs)⟩

/-- Step 2. The maximal set of edges is a spanning tree. -/
theorem trees_of_zorn (zorn : Zorn.{u}) : SpanningTrees.{u} := by
  intro V G hG
  obtain ⟨F, hF, hmax⟩ := exists_maximal zorn G
  have le : fromEdgeSet F ≤ G := by
    intro x y h
    exact hF.1 ((fromEdgeSet_adj F).mp h).1
  have : Nonempty V := hG.nonempty
  refine ⟨fromEdgeSet F, le, ⟨⟨fun u v => ?_⟩, hF.2⟩⟩
  by_contra apart
  -- an edge `xy` of `G` joins two different components
  obtain ⟨p⟩ := hG.preconnected u v
  obtain ⟨⟨⟨x, y⟩, xy⟩, -, hx, hy⟩ :=
    p.exists_boundary_dart {z | (fromEdgeSet F).Reachable u z} .rfl apart
  have split : ¬ (fromEdgeSet F).Reachable x y := fun h => hy (Reachable.trans hx h)
  -- by maximality `F` together with `xy` contains a cycle
  have cyc : ¬ (fromEdgeSet (insert s(x, y) F)).IsAcyclic := by
    intro ha
    have e := hmax _ ⟨Set.insert_subset xy hF.1, ha⟩ (Set.subset_insert _ _)
    have : s(x, y) ∈ F := e ▸ Set.mem_insert _ _
    exact split ((fromEdgeSet_adj F).mpr ⟨this, xy.ne⟩).reachable
  obtain ⟨w, q, hq⟩ := not_isAcyclic_iff_exists_isCycle.mp cyc
  have edges : ∀ e ∈ q.edges, (e = s(x, y) ∨ e ∈ F) ∧ ¬ e.IsDiag := fun e he => by
    simpa using q.edges_subset_edgeSet he
  -- this cycle uses `xy`
  have uses : s(x, y) ∈ q.edges := by
    by_contra hn
    refine hF.2 _ (hq.transfer (H := fromEdgeSet F) fun e he => ?_)
    have h := edges e he
    simpa using ⟨h.1.resolve_left (by rintro rfl; exact hn he), h.2⟩
  -- the rest of it connects `x` and `y` in `F`
  have rest := (adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨w, q, hq, uses⟩).2
  refine split (rest.mono ?_)
  intro a b hab
  simp only [deleteEdges_adj, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at hab ⊢
  tauto

/-- `set.choice.spanning-tree.proof`. The axiom of choice is equivalent to the statement that every
connected graph has a spanning tree. The third part records what Step 2 really uses, Zorn's lemma; the
cited step from choice to Zorn's lemma is `N8Sizes.Comparable.zorn_of_choice`. -/
theorem spanning_tree :
    (SpanningTrees.{u} → Choice.{u}) ∧ (Choice.{u} → SpanningTrees.{u}) ∧
    (Zorn.{u} → SpanningTrees.{u}) :=
  ⟨choice_of_trees, fun h => trees_of_zorn (zorn_of_choice h), trees_of_zorn⟩

end Arche.Lessons.Next.N8Choice.SpanningTree
