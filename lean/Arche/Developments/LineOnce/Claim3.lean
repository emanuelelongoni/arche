import Arche.Lessons.First.W9Graphs.OpenEuler

set_option autoImplicit false

open SimpleGraph

namespace Arche.Developments.LineOnce.Claim3

open Arche.Lessons.First.W9Graphs

/-!
Certificate for the claim `m3` of `dev.comb.graphs.eulerian.every-line-once`, stated in the problem
"Rounds without a common line".

A graph is a `SimpleGraph`, and a cycle is a closed `SimpleGraph.Walk` with `IsCycle`: it has an edge,
and it repeats no edge and, but for its end, no vertex.
-/

/-- A closed walk together with the vertex where it begins. -/
abbrev Round {V : Type*} (G : SimpleGraph V) := (v : V) × G.Walk v v

/-- The edge set of `G` is the disjoint union of the edge sets of the cycles in the list: all of them
are cycles, no edge occurs twice in all of them together, and every edge of `G` occurs. -/
def Divided {V : Type*} (G : SimpleGraph V) (C : List (Round G)) : Prop :=
  (∀ c ∈ C, c.2.IsCycle) ∧ (C.flatMap fun c => c.2.edges).Nodup ∧
    ∀ e, e ∈ G.edgeSet ↔ e ∈ C.flatMap fun c => c.2.edges

/-- What `Divided` says in the words of the page: every edge belongs to exactly one of the cycles. -/
lemma Divided.exactly_one {V : Type*} {G : SimpleGraph V} {C : List (Round G)} (h : Divided G C) :
    ∀ e ∈ G.edgeSet, ∃! i : Fin C.length, e ∈ (C.get i).2.edges := by
  intro e he
  obtain ⟨c, hc, hec⟩ := List.mem_flatMap.mp ((h.2.2 e).mp he)
  obtain ⟨i, rfl⟩ := List.get_of_mem hc
  refine ⟨i, hec, fun j hj => ?_⟩
  by_contra ne
  have dis := (List.nodup_flatMap.mp h.2.1).2
  rw [List.pairwise_iff_get] at dis
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact dis _ _ lt hj hec
  · exact dis _ _ lt hec hj

section Finite
variable {V : Type*} [Fintype V]

open Classical in
/-- If all degrees are even and there is an edge, there is a cycle: a longest walk without a repeated
edge is closed. -/
lemma exists_cycle (G : SimpleGraph V) (even : ∀ v, Even (G.degree v)) {x y : V} (e : G.Adj x y) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨a, b, p, hp, long⟩ := Walk.exists_isTrail_forall_isTrail_length_le_length G
  have closed : a = b := by
    by_contra ne
    exact ((Arche.Lessons.Graphs.Eulerian.parity p hp a
      (Arche.Lessons.Graphs.Eulerian.saturated p hp long)).mp (even a) ne).1 rfl
  subst b
  have pos := long x y (.cons e .nil) (by simp)
  refine ⟨a, p.cycleBypass, Walk.IsCircuit.isCycle_cycleBypass ⟨hp, ?_⟩⟩
  rintro rfl
  simp at pos

open Classical in
/-- Without the edges of a closed walk that repeats none, the degree of `x` is smaller by the number of
these edges at `x`. -/
lemma degree_without (G : SimpleGraph V) {v : V} (c : G.Walk v v) (nd : c.edges.Nodup) (x : V) :
    (G.deleteEdges {e | e ∈ c.edges}).degree x + (c.edges.countP fun e => x ∈ e) = G.degree x := by
  rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _),
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    have := c.edges_subset_edgeSet (e := e)
    simp only [incidenceFinset_eq_filter, Finset.mem_union, Finset.mem_filter, mem_edgeFinset,
      edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    tauto
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset, edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_filter] at h1 h2
    exact h1.1.2 h2.1

open Classical in
/-- Take away one cycle after the other. -/
theorem divide (n : ℕ) : ∀ G : SimpleGraph V, G.edgeSet.ncard = n → (∀ v, Even (G.degree v)) →
    ∃ C, Divided G C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn even
    by_cases some : ∃ x y, G.Adj x y
    · obtain ⟨x, y, e⟩ := some
      obtain ⟨v, c, hc⟩ := exists_cycle G even e
      have nd := hc.isTrail.edges_nodup
      let H := G.deleteEdges {e | e ∈ c.edges}
      have sub : H ≤ G := deleteEdges_le _
      have mem (e : Sym2 V) : e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ c.edges := by
        simp [H, edgeSet_deleteEdges]
      have fewer : H.edgeSet.ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard ⟨fun e he => ((mem e).mp he).1, fun h => ?_⟩ (Set.toFinite _)
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (by
          intro h
          exact hc.not_nil (Walk.edges_eq_nil.mp h))
        exact ((mem e).mp (h (c.edges_subset_edgeSet he))).2 he
      have evenH (x : V) : Even (H.degree x) := by
        have h1 := degree_without G c nd x
        have h2 := OpenEuler.visits c x
        have h3 := even x
        have h4 : [v, v].count x = 2 * [v].count x := by
          simp only [List.count_cons, List.count_nil]; omega
        rw [h4] at h2
        change H.degree x + _ = _ at h1
        rw [← h1, Nat.even_add] at h3
        refine h3.mpr ?_
        rw [Nat.even_iff]
        omega
      obtain ⟨C, cyc, ndC, all⟩ := ih _ fewer H rfl fun x => by convert evenH x
      have same : ((C.map fun d => (⟨d.1, d.2.mapLe sub⟩ : Round G)).flatMap fun d => d.2.edges) =
          C.flatMap fun d => d.2.edges := by
        rw [List.flatMap_map]
        simp
      refine ⟨⟨v, c⟩ :: C.map fun d => ⟨d.1, d.2.mapLe sub⟩, ?_, ?_, fun f => ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
          exact (cyc _ hd').mapLe sub
      · rw [List.flatMap_cons, same]
        exact List.nodup_append'.mpr ⟨nd, ndC, fun f h1 h2 => ((mem f).mp ((all f).mpr h2)).2 h1⟩
      · rw [List.flatMap_cons, same, List.mem_append, ← all, mem]
        have := c.edges_subset_edgeSet (e := f)
        tauto
    · refine ⟨[], by simp, by simp, fun e => ?_⟩
      simp only [List.flatMap_nil, List.not_mem_nil, iff_false]
      induction e using Sym2.inductionOn with
      | _ x y => exact fun h => some ⟨x, y, h⟩

end Finite

/-- The six points `1, …, 6` in a ring, that is, the numbers modulo `6`. Each is joined to all others
except the opposite one, which is three places further. -/
def ring : SimpleGraph (ZMod 6) where
  Adj i j := i ≠ j ∧ j ≠ i + 3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel ring.Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ j ≠ i + 3))

/-- A test for cycles that can be computed. -/
lemma cycle_of {V : Type*} {G : SimpleGraph V} {v : V} (w : G.Walk v v)
    (h : w.edges.Nodup ∧ w.length ≠ 0 ∧ w.support.tail.Nodup) : w.IsCycle :=
  (Walk.isCycle_def w).mpr ⟨(Walk.isTrail_def w).mpr h.1, fun e => h.2.1 (e ▸ rfl), h.2.2⟩

/-- The claim `m3`. -/
theorem certificate :
    -- every finite graph with even degrees, connected or not
    (∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, Even (G.degree v)) → ∃ C, Divided G C) ∧
    -- the six points are six different ones, and each is joined to the two next to it and the two
    -- after those
    (([1, 2, 3, 4, 5, 6] : List (ZMod 6)).Nodup ∧
      (∀ i : ZMod 6, i ∈ ([1, 2, 3, 4, 5, 6] : List (ZMod 6))) ∧
      ∀ i j, ring.Adj i j ↔ j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2) ∧
    -- twelve edges, and all degrees are four
    ring.edgeSet.ncard = 12 ∧ (∀ i, ring.degree i = 4) ∧
    -- the hexagon and two triangles
    (∃ C, Divided ring C ∧ C.map (fun c => c.2.support) =
      [[1, 2, 3, 4, 5, 6, 1], [1, 3, 5, 1], [2, 4, 6, 2]]) ∧
    -- four triangles
    ∃ C, Divided ring C ∧ C.map (fun c => c.2.support) =
      [[1, 2, 3, 1], [3, 4, 5, 3], [5, 6, 1, 5], [2, 4, 6, 2]] := by
  refine ⟨fun V _ G _ even => ?_, ⟨by decide, by decide, by decide⟩, ?_, by decide, ?_, ?_⟩
  · classical
    exact divide _ G rfl fun v => by convert even v
  · rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  · refine ⟨[⟨1, Walk.ofSupport [1, 2, 3, 4, 5, 6, 1] (by decide) (by decide)⟩,
      ⟨1, Walk.ofSupport [1, 3, 5, 1] (by decide) (by decide)⟩,
      ⟨2, Walk.ofSupport [2, 4, 6, 2] (by decide) (by decide)⟩], ⟨?_, by decide, ?_⟩, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨cycle_of _ (by decide), cycle_of _ (by decide), cycle_of _ (by decide)⟩
    · intro e
      induction e using Sym2.inductionOn with
      | _ i j => revert i j; decide
  · refine ⟨[⟨1, Walk.ofSupport [1, 2, 3, 1] (by decide) (by decide)⟩,
      ⟨3, Walk.ofSupport [3, 4, 5, 3] (by decide) (by decide)⟩,
      ⟨5, Walk.ofSupport [5, 6, 1, 5] (by decide) (by decide)⟩,
      ⟨2, Walk.ofSupport [2, 4, 6, 2] (by decide) (by decide)⟩], ⟨?_, by decide, ?_⟩, by decide⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨cycle_of _ (by decide), cycle_of _ (by decide), cycle_of _ (by decide),
        cycle_of _ (by decide)⟩
    · intro e
      induction e using Sym2.inductionOn with
      | _ i j => revert i j; decide

end Arche.Developments.LineOnce.Claim3
