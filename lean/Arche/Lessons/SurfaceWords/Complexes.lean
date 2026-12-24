import Arche.Lessons.SurfaceWords.Orbits

/-! Triangulated closed surfaces, as in (b) of top.surfaces.words: connected finite simplicial complexes
of dimension 2 in which the neighbours of each vertex form a cycle. Each edge lies in two triangles, and
the Euler characteristic is at most 2.

The bound `χ ≤ 2` is proved here with the flags of the complex (a triangle with an order of its three
vertices) and the method of comb.graphs.genus.proof: the three involutions that change one member of a flag
have products with two cycles for each vertex, each edge and each triangle. -/

open Equiv Equiv.Perm Finset
open Arche.Lessons.Graphs.Genus Arche.Lessons.SurfaceWords.Orbits
namespace Arche.Lessons.SurfaceWords.Complexes

variable {V : Type*} [DecidableEq V]

/-- The graph of a complex: two vertices are joined if they form a simplex. -/
def graph (K : Finset (Finset V)) : SimpleGraph V where
  Adj v w := v ≠ w ∧ {v, w} ∈ K
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A complex as in (b) of top.surfaces.words: `K` is a simplicial complex on the finite set `V`
(a set of nonempty subsets, with all points, closed under nonempty subsets), its simplices have at most
three vertices, its graph is connected, and the neighbours of each vertex `v` are the vertices
`c 0, …, c (k + 2)` of a cycle, in which two of them are joined exactly if they form a triangle with `v`. -/
structure IsSurface (K : Finset (Finset V)) : Prop where
  nonempty : ∅ ∉ K
  vertex : ∀ v, {v} ∈ K
  down : ∀ s ∈ K, ∀ t ⊆ s, t ≠ ∅ → t ∈ K
  dim : ∀ s ∈ K, s.card ≤ 3
  conn : (graph K).Connected
  link : ∀ v, ∃ (k : ℕ) (c : Fin (k + 3) → V), Function.Injective c ∧
    (∀ w, (∃ i, c i = w) ↔ (graph K).Adj v w) ∧
    ∀ i j, i ≠ j → ({v, c i, c j} ∈ K ↔ (SimpleGraph.cycleGraph (k + 3)).Adj i j)

/-- The edges. -/
def edges (K : Finset (Finset V)) := K.filter fun s => s.card = 2
/-- The triangles. -/
def triangles (K : Finset (Finset V)) := K.filter fun s => s.card = 3
/-- The Euler characteristic `n - E + F`. -/
def chi [Fintype V] (K : Finset (Finset V)) : ℤ := Fintype.card V - (edges K).card + (triangles K).card

variable {K : Finset (Finset V)}

/-- Three different vertices of a triangle. -/
def Tri (K : Finset (Finset V)) (v w x : V) : Prop := v ≠ w ∧ v ≠ x ∧ w ≠ x ∧ {v, w, x} ∈ K

lemma Tri.swap {v w x : V} (h : Tri K v w x) : Tri K w v x :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [insert_comm]; exact h.2.2.2⟩

lemma Tri.flip {v w x : V} (h : Tri K v w x) : Tri K v x w :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [pair_comm]; exact h.2.2.2⟩

lemma Tri.adj {v w x : V} (s : IsSurface K) (h : Tri K v w x) : (graph K).Adj v w :=
  ⟨h.1, s.down _ h.2.2.2 _ (by intro a; simp; tauto) (by simp)⟩

/-- Each edge lies in exactly two triangles. -/
lemma two_triangles (s : IsSurface K) {v w : V} (h : (graph K).Adj v w) :
    ∃ a b, a ≠ b ∧ ∀ x, Tri K v w x ↔ x = a ∨ x = b := by
  obtain ⟨k, c, inj, nb, tri⟩ := s.link v
  obtain ⟨i, rfl⟩ := (nb w).mpr h
  have deg : ((SimpleGraph.cycleGraph (k + 3)).neighborFinset i).card = 2 :=
    SimpleGraph.cycleGraph_degree_three_le
  obtain ⟨p, q, pq, e⟩ := card_eq_two.mp deg
  have mem (j) : (SimpleGraph.cycleGraph (k + 3)).Adj i j ↔ j = p ∨ j = q := by
    rw [← SimpleGraph.mem_neighborFinset, e]; simp
  refine ⟨c p, c q, inj.ne pq, fun x => ⟨fun t => ?_, ?_⟩⟩
  · obtain ⟨j, rfl⟩ := (nb x).mpr (t.flip.adj s)
    have ij : i ≠ j := fun e => t.2.2.1 (congrArg c e)
    exact ((mem j).mp ((tri i j ij).mp t.2.2.2)).imp (congrArg c) (congrArg c)
  · have key (j) (hj : (SimpleGraph.cycleGraph (k + 3)).Adj i j) : Tri K v (c i) (c j) :=
      ⟨h.1, ((nb _).mp ⟨j, rfl⟩).1, inj.ne hj.ne, (tri i j hj.ne).mpr hj⟩
    rintro (rfl | rfl)
    · exact key p ((mem p).mpr (Or.inl rfl))
    · exact key q ((mem q).mpr (Or.inr rfl))

/-- The triangles at a vertex are connected through common edges. -/
lemma link_induction (s : IsSurface K) (v : V) (P : V → Prop)
    (step : ∀ w x, Tri K v w x → P w → P x) {a b : V} (ha : (graph K).Adj v a)
    (hb : (graph K).Adj v b) (h : P a) : P b := by
  obtain ⟨k, c, inj, nb, tri⟩ := s.link v
  obtain ⟨i, rfl⟩ := (nb a).mpr ha
  obtain ⟨j, rfl⟩ := (nb b).mpr hb
  have : (SimpleGraph.cycleGraph (k + 3)).Reachable i j := SimpleGraph.connected_cycleGraph_add_one.preconnected i j
  obtain ⟨p⟩ := this
  induction p with
  | nil => exact h
  | cons e p ih =>
    refine ih ((nb _).mp ⟨_, rfl⟩) (step _ _ ⟨((nb _).mp ⟨_, rfl⟩).1, ((nb _).mp ⟨_, rfl⟩).1,
      inj.ne e.ne, (tri _ _ e.ne).mpr e⟩ h) hb

lemma exists_neighbour (s : IsSurface K) (v : V) : ∃ w, (graph K).Adj v w := by
  obtain ⟨k, c, -, nb, -⟩ := s.link v
  exact ⟨c 0, (nb _).mp ⟨0, rfl⟩⟩

/-- A vertex has at least three neighbours, so there are at least four vertices. -/
lemma four_le [Fintype V] (s : IsSurface K) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := s.conn.nonempty
  obtain ⟨k, c, inj, nb, -⟩ := s.link v
  have : Function.Injective (fun o : Option (Fin (k + 3)) => o.elim v c) := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact absurd e ((nb _).mp ⟨j, rfl⟩).1
    · exact absurd e.symm ((nb _).mp ⟨i, rfl⟩).1
    · exact congrArg some (inj e)
  have := Fintype.card_le_of_injective _ this
  simp at this; omega

/-- `3F = 2E`: count the pairs of an edge in a triangle. -/
lemma three_two (s : IsSurface K) : 3 * (triangles K).card = 2 * (edges K).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := edges K) (t := triangles K)
    (fun e t => e ⊆ t)
  rw [sum_const_nat (m := 2), sum_const_nat (m := 3)] at this
  · omega
  · intro t ht
    obtain ⟨hK, h3⟩ := mem_filter.mp ht
    have : (edges K).bipartiteBelow (fun e t => e ⊆ t) t = t.powersetCard 2 := by
      ext e
      simp only [bipartiteBelow, edges, mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨s.down t hK e h.1 (by
        rintro rfl; simp at h), h.2⟩, h.1⟩⟩
    rw [this, card_powersetCard, h3]; rfl
  · intro e he
    obtain ⟨hK, h2⟩ := mem_filter.mp he
    obtain ⟨v, w, vw, rfl⟩ := card_eq_two.mp h2
    obtain ⟨a, b, ab, h⟩ := two_triangles s (v := v) (w := w) ⟨vw, hK⟩
    have ha := (h a).mpr (Or.inl rfl)
    have hb := (h b).mpr (Or.inr rfl)
    have : (triangles K).bipartiteAbove (fun e t => e ⊆ t) {v, w} = {{v, w, a}, {v, w, b}} := by
      ext t
      simp only [bipartiteAbove, triangles, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨tK, t3⟩, sub⟩
        have : (t \ {v, w}).card = 1 := by rw [card_sdiff_of_subset sub, t3, h2]
        obtain ⟨x, hx⟩ := card_eq_one.mp this
        have te : t = {v, w, x} := by
          have := sdiff_union_of_subset sub
          rw [hx] at this; rw [← this]; ext; simp; tauto
        have nx : x ∉ ({v, w} : Finset V) := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
        simp only [mem_insert, mem_singleton, not_or] at nx
        rcases (h x).mp ⟨vw, Ne.symm nx.1, Ne.symm nx.2, te ▸ tK⟩ with rfl | rfl
        · exact Or.inl te
        · exact Or.inr te
      · have key (x) (t : Tri K v w x) : ({v, w, x} ∈ K ∧ ({v, w, x} : Finset V).card = 3) ∧
            {v, w} ⊆ ({v, w, x} : Finset V) :=
          ⟨⟨t.2.2.2, card_eq_three.mpr ⟨v, w, x, t.1, t.2.1, t.2.2.1, rfl⟩⟩, by
            intro a; simp; tauto⟩
        rintro (rfl | rfl)
        · exact key a ha
        · exact key b hb
    rw [this, card_pair]
    intro e
    have : a ∈ ({v, w, b} : Finset V) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    exacts [ha.2.1 rfl, ha.2.2.1 rfl, ab rfl]

end Arche.Lessons.SurfaceWords.Complexes
