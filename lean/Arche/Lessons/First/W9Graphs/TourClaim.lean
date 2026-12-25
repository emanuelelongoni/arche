import Arche.Lessons.Graphs.Eulerian
import Arche.Lessons.Graphs.Ore

/-!
# An Eulerian walk does not give a tour through all points

The vertices `1, 2, 3, 4, 5` of the text are `0, 1, 2, 3, 4` here.
-/

namespace Arche.Lessons.First.W9Graphs.TourClaim

open SimpleGraph Walk

/-- comb.walks.false-vertices, the claim: a connected graph with at least three vertices in which
all degrees are even has a cycle through all vertices. -/
def Claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 3 ≤ n → G.Connected →
    (∀ v, Even (G.degree v)) → ∃ (a : Fin n) (c : G.Walk a a), c.IsCycle ∧ ∀ v, v ∈ c.support

/-- Apart from the common point `0`: the vertices `1, 2` are on one side, `3, 4` on the other. -/
def left (v : Fin 5) : Prop := v = 1 ∨ v = 2

instance : DecidablePred left := fun v => inferInstanceAs (Decidable (v = 1 ∨ v = 2))

/-- The two triangles `0, 1, 2` and `0, 3, 4`. -/
def G : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ (a = 0 ∨ b = 0 ∨ (left a ↔ left b))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a = 0 ∨ b = 0 ∨ (left a ↔ left b))))

/-- The edges are those of the two triangles. -/
theorem edges : G.edgeSet =
    {s(0, 1), s(1, 2), s(2, 0), s(0, 3), s(3, 4), s(4, 0)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a b
    decide

theorem connected : G.Connected := by
  have all (v : Fin 5) : G.Reachable 0 v := by
    by_cases h : v = 0
    · exact h ▸ .rfl
    · exact Adj.reachable ⟨Ne.symm h, Or.inl rfl⟩
  exact ⟨fun a b => (all a).symm.trans (all b)⟩

theorem degrees : G.degree 0 = 4 ∧ ∀ v, v ≠ 0 → G.degree v = 2 := by decide

theorem even (v : Fin 5) : Even (G.degree v) := by
  by_cases h : v = 0
  · rw [h, degrees.1]; decide
  · rw [degrees.2 v h]; decide

/-- The closed walk `1, 2, 3, 1, 4, 5, 1` of the text. -/
def tour : G.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 0) (by decide)
    (.cons (v := 3) (by decide) (.cons (v := 4) (by decide) (.cons (v := 0) (by decide) .nil)))))

/-- It uses every edge exactly once. -/
theorem tour_eulerian : tour.IsEulerian := by
  have : ∀ a b, G.Adj a b → tour.edges.count s(a, b) = 1 := by decide
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b => convert this a b he

/-- Without the vertex `0` no edge leads from `{1, 2}` to `{3, 4}`, so no walk does. -/
theorem same_side {a b : Fin 5} (p : G.Walk a b) (miss : 0 ∉ p.support) :
    left a ↔ left b := by
  induction p with
  | nil => rfl
  | @cons a d b e q ih =>
    rw [support_cons, List.mem_cons, not_or] at miss
    have hd : d ≠ 0 := fun h => miss.2 (h ▸ q.start_mem_support)
    rcases e.2 with h | h | h
    · exact absurd h.symm miss.1
    · exact absurd h hd
    · exact h.trans (ih miss.2)

/-- There is no cycle through all vertices. -/
theorem no_cycle {a : Fin 5} (c : G.Walk a a) (hc : c.IsCycle) : ¬ ∀ v, v ∈ c.support := by
  intro all
  -- Start the cycle at the common point.
  have hd : (c.rotate 0 (all 0)).IsCycle := hc.rotate (all 0)
  have alld (v : Fin 5) : v ∈ (c.rotate 0 (all 0)).support := (mem_support_rotate_iff ..).mpr (all v)
  generalize c.rotate 0 (all 0) = d at hd alld
  -- Without the common point it is a path `p` through the other four vertices.
  obtain ⟨x, y, p, miss, rest⟩ : ∃ (x y : Fin 5) (p : G.Walk x y),
      0 ∉ p.support ∧ ∀ v, v ≠ 0 → v ∈ p.support := by
    cases d with
    | nil => simp at hd
    | @cons _ x _ e t =>
      have ht : t.IsPath := ((cons_isCycle_iff ..).mp hd).1
      have nn : ¬ t.Nil := fun h => e.ne h.eq.symm
      have split : t.dropLast.support ++ [0] = t.support := by
        rw [← support_concat _ (t.adj_penultimate nn), concat_dropLast]
      have nd : (t.dropLast.support ++ [0]).Nodup := split ▸ ht.support_nodup
      refine ⟨x, _, t.dropLast, fun h => ?_, fun v hv => ?_⟩
      · exact List.disjoint_of_nodup_append nd h (by simp)
      · have := alld v
        rw [support_cons, List.mem_cons, ← split, List.mem_append, List.mem_singleton] at this
        tauto
  -- But it would lead from `1` to `3`.
  have side (v : Fin 5) (hv : v ≠ 0) : left x ↔ left v :=
    same_side (p.takeUntil v (rest v hv))
      (fun h => miss (p.support_takeUntil_subset_support _ h))
  have := (side 1 (by decide)).symm.trans (side 3 (by decide))
  revert this
  decide

/-- comb.walks.false-vertices.witness. Two triangles with a common point: connected, degrees `4`
and `2`, a closed walk that uses every edge exactly once, and no cycle through all vertices. So the
claim is false. -/
theorem refuted :
    (G.edgeSet = {s(0, 1), s(1, 2), s(2, 0), s(0, 3), s(3, 4), s(4, 0)} ∧ G.Connected ∧
      (G.degree 0 = 4 ∧ ∀ v, v ≠ 0 → G.degree v = 2) ∧
      (tour.support = [0, 1, 2, 0, 3, 4, 0] ∧ tour.IsEulerian) ∧
      ¬ ∃ (a : Fin 5) (c : G.Walk a a), c.IsCycle ∧ ∀ v, v ∈ c.support) ∧ ¬ Claim := by
  have none : ¬ ∃ (a : Fin 5) (c : G.Walk a a), c.IsCycle ∧ ∀ v, v ∈ c.support :=
    fun ⟨_, c, hc, all⟩ => no_cycle c hc all
  exact ⟨⟨edges, connected, degrees, ⟨rfl, tour_eulerian⟩, none⟩,
    fun h => none (h 5 G (by norm_num) connected even)⟩

/-- The remark, first part: closed walks through all edges are read off the degrees
(comb.graphs.eulerian). -/
theorem remark_edges {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (conn : H.Connected) :
    (∃ (x : V) (p : H.Walk x x), p.IsEulerian) ↔ ∀ x, Even (H.degree x) :=
  Arche.Lessons.Graphs.Eulerian.circuit conn

/-- The remark, second part: Ore's condition on the degrees suffices for a cycle through all
vertices (comb.graphs.ore). -/
theorem remark_vertices {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hn : 3 ≤ Fintype.card V)
    (ore : ∀ x y, x ≠ y → ¬ H.Adj x y → Fintype.card V ≤ H.degree x + H.degree y) :
    ∃ (a : V) (c : H.Walk a a), c.IsCycle ∧ ∀ v, v ∈ c.support := by
  classical
  obtain ⟨a, c, hc⟩ := (Arche.Lessons.Graphs.Ore.both H hn).1 ore (by omega)
  exact ⟨a, c, hc.isCycle, hc.mem_support⟩

end Arche.Lessons.First.W9Graphs.TourClaim
