import Arche.Lessons.CombWqo.Shared

/-! Graphs whose components are paths, or paths and cycles (x.comb.wqo.paths-and-cycles). -/

open SimpleGraph Relation
namespace Arche.Lessons.CombWqo.PathsAndCycles
open GraphMinors
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The set `𝒫`: each component is a path with `n + 1` vertices, `n ≥ 0`. -/
def InP (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, ∃ n, Nonempty (G.induce c.supp ≃g pathGraph (n + 1))

/-- The set `𝒬`: each component is a path or a cycle. -/
def InQ (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, (∃ n, Nonempty (G.induce c.supp ≃g pathGraph (n + 1))) ∨
    ∃ n, 3 ≤ n ∧ Nonempty (G.induce c.supp ≃g cycleGraph n)

/-- Each vertex has at most two neighbours. -/
def Two (G : SimpleGraph V) : Prop :=
  ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ a = c ∨ b = c

/-- The triangle. -/
abbrev K3 : SimpleGraph (Fin 3) := ⊤
/-- The star with three rays. -/
abbrev K13 : SimpleGraph (Fin 1 ⊕ Fin 3) := completeBipartiteGraph (Fin 1) (Fin 3)

/-! ### Starting at a vertex and always going on -/

/-- The vertices of a connected set form a path, if each vertex has at most two neighbours: a
longest path in the set runs through all of it. (Its ends may be neighbours.) -/
lemma cover [Finite V] (two : Two G) {A : Set V} (con : (G.induce A).Connected) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj ∧ ∀ x, x ∈ l ↔ x ∈ A := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨a, ha⟩, link⟩ := GraphMinors.connected_iff.1 con
  let P (n : ℕ) : Prop := ∃ l : List V, l.length = n ∧ l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj ∧
    ∀ x ∈ l, x ∈ A
  have bound (n) (h : P n) : n ≤ Fintype.card V := by
    obtain ⟨l, rfl, -, nd, -⟩ := h; exact nd.length_le_card
  have start : P 1 := ⟨[a], rfl, by simp, by simp, by simp, by simpa using ha⟩
  obtain ⟨l, hl, ne, nd, ch, sub⟩ := Nat.findGreatest_spec (bound 1 start) start
  have mx (n) (h : P n) : n ≤ l.length := hl ▸ Nat.le_findGreatest (bound n h) h
  have pos := List.length_pos_iff.2 ne
  have adj := List.isChain_iff_getElem.1 ch
  have closed (x y) (hx : x ∈ l) (hy : y ∈ A) (e : G.Adj x y) : y ∈ l := by
    by_contra hn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have ndc : (y :: l).Nodup := List.nodup_cons.2 ⟨hn, nd⟩
    by_cases h0 : i = 0
    · -- the path could begin one vertex earlier
      subst h0
      have := mx (l.length + 1) ⟨y :: l, rfl, by simp, ndc, by
        cases l with
        | nil => exact (ne rfl).elim
        | cons z l => exact List.isChain_cons_cons.2 ⟨by simpa using e.symm, ch⟩, by
        simpa using ⟨hy, sub⟩⟩
      omega
    by_cases h1 : i + 1 = l.length
    · -- the path could go on
      have := mx (l.length + 1) ⟨l ++ [y], by simp, by simp,
        (List.perm_append_singleton y l).nodup_iff.2 ndc, by
          refine List.isChain_append.2 ⟨ch, by simp, fun u hu v hv => ?_⟩
          rw [List.getLast?_eq_getElem?, ← h1, Nat.add_sub_cancel, List.getElem?_eq_getElem hi] at hu
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hu hv
          rw [← hu, ← hv]; exact e, by
          intro x hx
          rcases List.mem_append.1 hx with h | h
          · exact sub x h
          · rw [List.mem_singleton.1 h]; exact hy⟩
      omega
    · -- an inner vertex has two neighbours already
      have e1 := adj i (by omega)
      have e2 := adj (i - 1) (by omega)
      simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)] at e2
      rcases two _ _ _ _ e1 e2.symm e with h | h | h
      · have := (nd.getElem_inj_iff).1 h; omega
      · exact hn (h ▸ List.getElem_mem _)
      · exact hn (h ▸ List.getElem_mem _)
  refine ⟨l, ne, nd, ch, fun x => ⟨sub x, fun hx => ?_⟩⟩
  have h0 : l[0] ∈ l := List.getElem_mem _
  have := link _ (sub _ h0) x hx
  induction this with
  | refl => exact h0
  | tail _ s ih => exact closed _ _ (ih s.2.1) s.2.2 s.1

/-- So a component is a path or a cycle. -/
lemma component [Finite V] (two : Two G) : InQ G := by
  intro c
  obtain ⟨l, ne, nd, ch, mem⟩ := cover two c.connected_toSimpleGraph
  have pos := List.length_pos_iff.2 ne
  have adj := List.isChain_iff_getElem.1 ch
  have inj {i j : ℕ} {hi : i < l.length} {hj : j < l.length} (h : l[i] = l[j]) : i = j :=
    (nd.getElem_inj_iff).1 h
  let f : Fin l.length ≃ c.supp := Equiv.ofBijective (fun i => ⟨l[i], (mem _).1 (List.getElem_mem _)⟩)
    ⟨fun i j h => Fin.ext (inj (congrArg Subtype.val h)), fun ⟨x, hx⟩ => by
      obtain ⟨i, hi, h⟩ := List.getElem_of_mem ((mem x).2 hx)
      exact ⟨⟨i, hi⟩, Subtype.ext h⟩⟩
  -- two neighbours that do not follow each other are the ends
  have far {i j : ℕ} (hij : i < j) (hj : j < l.length) (e : G.Adj (l[i]) l[j]) :
      i + 1 = j ∨ (i = 0 ∧ j + 1 = l.length) := by
    by_contra! h
    have h1 := adj i (by omega)
    by_cases h0 : i = 0
    · have a1 := adj j (by have := h.2 h0; omega)
      have a2 := adj (j - 1) (by omega)
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ j)] at a2
      rcases two _ _ _ _ a1 a2.symm e.symm with q | q | q <;> have := inj q <;> omega
    · have a2 := adj (i - 1) (by omega)
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ i)] at a2
      rcases two _ _ _ _ h1 a2.symm e with q | q | q <;> have := inj q <;> omega
  by_cases cyc : 3 ≤ l.length ∧ G.Adj (l[0]) (l[l.length - 1])
  · right
    refine ⟨l.length, cyc.1, ⟨(⟨f, fun {i j} => ?_⟩ : cycleGraph l.length ≃g _).symm⟩⟩
    change G.Adj (l[(i : ℕ)]'i.2) (l[(j : ℕ)]'j.2) ↔ _
    have key : ∀ i j : Fin l.length, i < j →
        (G.Adj (l[(i : ℕ)]'i.2) (l[(j : ℕ)]'j.2) ↔ (i.val + 1 = j ∨ (i.val = 0 ∧ j.val + 1 = l.length))) := by
      intro i j hij
      refine ⟨fun e => far hij j.2 e, ?_⟩
      rintro (h | ⟨h, h'⟩)
      · have := adj i (by omega); simpa only [h] using this
      · have := cyc.2
        simpa only [← h', Nat.add_sub_cancel, ← h] using this
    rw [cycleGraph_adj']
    rcases lt_trichotomy i j with h | rfl | h
    · rw [key i j h, Fin.coe_sub_iff_le.2 h.le, Fin.coe_sub_iff_lt.2 h]
      have := i.2; have := j.2; have : i.val < j := h; omega
    · have : (i - i).val = 0 := by rw [Fin.coe_sub_iff_le.2 le_rfl, Nat.sub_self]
      simp [this]
    · rw [G.adj_comm, key j i h, Fin.coe_sub_iff_le.2 h.le, Fin.coe_sub_iff_lt.2 h]
      have := i.2; have := j.2; have : j.val < i := h; omega
  · left
    have path : ∀ i j : Fin l.length, i < j →
        (G.Adj (l[(i : ℕ)]'i.2) (l[(j : ℕ)]'j.2) ↔ i.val + 1 = j) := by
      intro i j hij
      constructor
      · intro e
        rcases far hij j.2 e with h | ⟨h, h'⟩
        · exact h
        · by_contra ne
          refine cyc ⟨by have : i.val < j := hij; omega, ?_⟩
          simpa only [h, (by omega : j.val = l.length - 1)] using e
      · intro h
        have := adj i (by omega); simpa only [h] using this
    have g : pathGraph l.length ≃g G.induce c.supp := ⟨f, fun {i j} => by
      change G.Adj (l[(i : ℕ)]'i.2) (l[(j : ℕ)]'j.2) ↔ _
      rw [pathGraph_adj]
      rcases lt_trichotomy i j with h | rfl | h
      · rw [path i j h]; have : i.val < j := h; omega
      · simp
      · rw [G.adj_comm, path j i h]; have : j.val < i := h; omega⟩
    refine ⟨l.length - 1, ⟨?_⟩⟩
    rw [Nat.sub_add_cancel pos]
    exact g.symm

/-- A finite graph is in `𝒬` exactly if each vertex has at most two neighbours. -/
lemma inQ_iff [Finite V] : InQ G ↔ Two G := by
  refine ⟨fun h => ?_, component⟩
  intro v a b c ha hb hc
  have mem {x} (hx : G.Adj v x) : x ∈ (G.connectedComponentMk v).supp :=
    (ConnectedComponent.eq.2 hx.reachable).symm
  let v' : (G.connectedComponentMk v).supp := ⟨v, rfl⟩
  have goal (n) (K : SimpleGraph (Fin n)) (e : G.induce (G.connectedComponentMk v).supp ≃g K)
      (hK : Two K) : a = b ∨ a = c ∨ b = c := by
    have ad {x} (hx : G.Adj v x) : K.Adj (e v') (e ⟨x, mem hx⟩) := e.map_rel_iff.2 hx
    simpa using hK _ _ _ _ (ad ha) (ad hb) (ad hc)
  rcases h (G.connectedComponentMk v) with ⟨n, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
  · refine goal _ _ e fun x p q r h1 h2 h3 => ?_
    rw [pathGraph_adj] at h1 h2 h3
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine goal _ _ e fun x p q r h1 h2 h3 => ?_
    have t {y : Fin (m + 2)} (h : (cycleGraph (m + 2)).Adj x y) : y = x - 1 ∨ y = x + 1 := by
      rw [cycleGraph_adj] at h
      rcases h with h | h
      · left; rw [← h]; abel
      · right; rw [← h]; abel
    rcases t h1 with rfl | rfl <;> rcases t h2 with rfl | rfl <;> rcases t h3 with rfl | rfl <;>
      simp

/-- A graph is in `𝒫` exactly if it is in `𝒬` and has no cycle. -/
lemma inP_iff [Finite V] : InP G ↔ Two G ∧ G.IsAcyclic := by
  classical
  constructor
  · intro h
    refine ⟨inQ_iff.1 fun c => Or.inl (h c), fun v p hp => ?_⟩
    obtain ⟨n, ⟨e⟩⟩ := h (G.connectedComponentMk v)
    have ac : (G.induce (G.connectedComponentMk v).supp).IsAcyclic :=
      e.isAcyclic_iff.2 (isAcyclic_pathGraph _)
    have sup : ∀ x ∈ p.support, x ∈ (G.connectedComponentMk v).supp := fun x hx =>
      (ConnectedComponent.eq.2 (p.takeUntil x hx).reachable).symm
    exact ac (p.induce _ sup) (Walk.isCycle_induce.2 hp)
  · rintro ⟨two, ac⟩ c
    refine (component two c).resolve_right ?_
    rintro ⟨n, hn, ⟨e⟩⟩
    exact isAcyclic_iff_free_cycleGraph.1 (ac.induce c.supp) n hn ⟨e.symm.toCopy⟩

/-! ### Steps 1 and 2 -/

/-- Step 1. The vertices of a branch set form a path. If it is a single vertex, at most two edges
lead to other branch sets; otherwise only the ends have an edge that leaves, and only one each. -/
lemma step1 [Finite V] (two : Two G) (h : IsMinor H G) : Two H := by
  obtain ⟨B, con, dis, edge⟩ := h
  intro x k1 k2 k3 h1 h2 h3
  by_contra! ne
  obtain ⟨l, nil, nd, ch, mem⟩ := cover two (con x)
  have adj := List.isChain_iff_getElem.1 ch
  have pos := List.length_pos_iff.2 nil
  have dif {k k' : W} {a b : V} (ha : a ∈ B k) (hb : b ∈ B k') (n : k ≠ k') : a ≠ b := by
    rintro rfl; exact Set.disjoint_left.1 (dis k k' n) ha hb
  obtain ⟨a1, m1, b1, n1, e1⟩ := edge x k1 h1
  obtain ⟨a2, m2, b2, n2, e2⟩ := edge x k2 h2
  obtain ⟨a3, m3, b3, n3, e3⟩ := edge x k3 h3
  -- a vertex with a neighbour in the branch set has only one edge to other branch sets
  have once {a z b b' : V} {k k' : W} (hz : z ∈ B x) (e0 : G.Adj a z) (hk : x ≠ k) (hk' : x ≠ k')
      (n : k ≠ k') (hb : b ∈ B k) (hb' : b' ∈ B k') (e : G.Adj a b) (e' : G.Adj a b') : False := by
    rcases two _ _ _ _ e0 e e' with q | q | q
    · exact dif hz hb hk q
    · exact dif hz hb' hk' q
    · exact dif hb hb' n q
  by_cases len : l.length = 1
  · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 len
    have s {a} (h : a ∈ B x) : a = z := by simpa using (mem a).2 h
    obtain rfl := s m1; obtain rfl := s m2; obtain rfl := s m3
    rcases two _ _ _ _ e1 e2 e3 with q | q | q
    exacts [dif n1 n2 ne.1 q, dif n1 n3 ne.2.1 q, dif n2 n3 ne.2.2 q]
  have inB (i) (hi : i < l.length) : l[i] ∈ B x := (mem _).1 (List.getElem_mem _)
  have near {a} (h : a ∈ B x) : ∃ z ∈ B x, G.Adj a z := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem a).2 h)
    by_cases h0 : i + 1 < l.length
    · exact ⟨_, inB _ h0, adj i h0⟩
    · have := adj (i - 1) (by omega)
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
      exact ⟨_, inB (i - 1) (by omega), this.symm⟩
  have ends {a b k} (h : a ∈ B x) (hk : x ≠ k) (hb : b ∈ B k) (e : G.Adj a b) :
      a = l[0] ∨ a = l[l.length - 1] := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem a).2 h)
    by_contra! q
    have i0 : i ≠ 0 := fun h => q.1 (by simp only [h])
    have i1 : i ≠ l.length - 1 := fun h => q.2 (by simp only [h])
    have a1 := adj i (by omega)
    have a2 := adj (i - 1) (by omega)
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ i)] at a2
    rcases two _ _ _ _ a1 a2.symm e with r | r | r
    · have := (nd.getElem_inj_iff).1 r; omega
    · exact dif (inB _ _) hb hk r
    · exact dif (inB _ _) hb hk r
  have clash {a a' b b' : V} {k k' : W} (h : a ∈ B x) (q : a = a') (hk : x ≠ k) (hk' : x ≠ k')
      (n : k ≠ k') (hb : b ∈ B k) (hb' : b' ∈ B k') (e : G.Adj a b) (e' : G.Adj a' b') : False := by
    subst q
    obtain ⟨z, hz, e0⟩ := near h
    exact once hz e0 hk hk' n hb hb' e e'
  have c12 := fun q => clash m1 q h1.ne h2.ne ne.1 n1 n2 e1 e2
  have c13 := fun q => clash m1 q h1.ne h3.ne ne.2.1 n1 n3 e1 e3
  have c23 := fun q => clash m2 q h2.ne h3.ne ne.2.2 n2 n3 e2 e3
  rcases ends m1 h1.ne n1 e1 with q1 | q1 <;> rcases ends m2 h2.ne n2 e2 with q2 | q2 <;>
    rcases ends m3 h3.ne n3 e3 with q3 | q3 <;>
    first
      | exact c12 (q1.trans q2.symm)
      | exact c13 (q1.trans q3.symm)
      | exact c23 (q2.trans q3.symm)

/-- Step 2. A cycle in a minor gives a cycle in the graph: one goes through the branch sets and
closes the way inside of them. A graph has a cycle if the ends of an edge are joined without it. -/
lemma step2 (ac : G.IsAcyclic) (h : IsMinor H G) : H.IsAcyclic := by
  obtain ⟨B, con, dis, edge⟩ := h
  have same {x : V} {h k : W} (hh : x ∈ B h) (hk : x ∈ B k) : h = k := by
    by_contra ne; exact Set.disjoint_left.1 (dis h k ne) hh hk
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro x y e
  rw [isBridge_iff]
  intro way
  obtain ⟨a, ha, b, hb, ab⟩ := edge x y e
  refine no_way_around ac ab ?_
  have inside {h : W} {p q : V} (hp : p ∈ B h) (hq : q ∈ B h) :
      Link (G.deleteEdges {s(a, b)}) Set.univ p q := by
    refine ((GraphMinors.connected_iff.1 (con h)).2 p hp q hq).mono ?_ (Set.subset_univ _)
    intro u hu v hv uv
    rw [deleteEdges_adj]
    refine ⟨uv, fun r => e.ne ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at r
    rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (same ha hu).trans (same hb hv).symm
    · exact (same ha hv).trans (same hb hu).symm
  rw [reachable_iff_reflTransGen] at way
  have lift : ∀ z, ReflTransGen (H.deleteEdges {s(x, y)}).Adj x z → ∀ g ∈ B z,
      Link (G.deleteEdges {s(a, b)}) Set.univ a g := by
    intro z h
    induction h with
    | refl => exact fun g hg => inside ha hg
    | @tail u v _ s ih =>
      intro g hg
      rw [deleteEdges_adj] at s
      obtain ⟨p, hp, q, hq, pq⟩ := edge u v s.1
      refine Link.trans' (ReflTransGen.tail (ih p hp) ⟨?_, trivial, trivial⟩) (inside hq hg)
      rw [deleteEdges_adj]
      refine ⟨pq, fun r => s.2 ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at r ⊢
      rcases r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨same hp ha, same hq hb⟩
      · exact Or.inr ⟨same hp hb, same hq ha⟩
  exact lift y way b hb

/-! ### Step 3 -/

/-- A vertex with three neighbours is a star. -/
lemma star_minor (h : ¬ Two G) : IsMinor K13 G := by
  unfold Two at h
  push Not at h
  obtain ⟨v, a, b, c, ha, hb, hc, h1, h2, h3⟩ := h
  refine (hasSubdiv_of_hom (Sum.elim (fun _ => v) ![a, b, c]) ?_ ?_).isMinor
  · rintro (i | i) (j | j) q
    · exact congrArg _ (Subsingleton.elim _ _)
    · fin_cases j <;> simp at q
      exacts [(ha.ne q).elim, (hb.ne q).elim, (hc.ne q).elim]
    · fin_cases i <;> simp at q
      exacts [(ha.ne q.symm).elim, (hb.ne q.symm).elim, (hc.ne q.symm).elim]
    · congr 1
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro (i | i) (j | j) q
    · simp at q
    · fin_cases j <;> simpa
    · fin_cases i <;> simpa using Adj.symm ‹_›
    · simp at q

/-- The star is not in `𝒬`. -/
lemma star_not : ¬ Two K13 := fun h => by
  simpa using h (.inl 0) (.inr 0) (.inr 1) (.inr 2) (by simp) (by simp) (by simp)

/-- The triangle has a cycle. -/
lemma triangle_not : ¬ K3.IsAcyclic := fun h => by
  have := unique_neighbour h (r := 0) (c := 1) (c' := 2) (by simp) (by simp)
    (.single ⟨by simp, by simp, by simp⟩)
  simp at this

/-- A cycle is a subdivision of the triangle. -/
lemma triangle_minor (h : ¬ G.IsAcyclic) : IsMinor K3 G := by
  rw [isAcyclic_iff_free_cycleGraph] at h
  push Not at h
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨f⟩ : cycleGraph (m + 3) ⊑ G := h
  let g (k : ℕ) : V := f (Fin.ofNat (m + 3) k)
  have gi {i j : ℕ} (hi : i < m + 3) (hj : j < m + 3) (h : g i = g j) : i = j := by
    have := congrArg Fin.val (f.injective h)
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  have ga (i : ℕ) : G.Adj (g i) (g (i + 1)) := by
    have : Fin.ofNat (m + 3) (i + 1) = Fin.ofNat (m + 3) i + 1 := by
      ext; simp [Fin.ofNat, Fin.val_add]
    refine f.toHom.map_adj ((cycleGraph_adj (n := m + 1)).2 (Or.inr ?_))
    rw [this]; exact add_sub_cancel_left _ _
  have g0 : g (m + 3) = g 0 := by
    have : Fin.ofNat (m + 3) (m + 3) = Fin.ofNat (m + 3) 0 := by ext; simp [Fin.ofNat]
    exact congrArg f this
  -- the branch vertices are the first three; the path from the third to the first is the rest
  let T : List V := (List.range' 3 m).map g
  have memT {v} (h : v ∈ T) : ∃ i, 3 ≤ i ∧ i < m + 3 ∧ v = g i := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range'_1] at hi
    exact ⟨i, hi.1, by omega, rfl⟩
  have ndT : T.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj q => ?_) (List.nodup_range' ..)
    rw [List.mem_range'_1] at hi hj
    exact gi (by omega) (by omega) q
  have out (i) (hi : i < 3) : g i ∉ T := fun h => by
    obtain ⟨j, h1, h2, q⟩ := memT h
    have := gi (by omega) h2 q
    omega
  have chT : (g 2 :: (T ++ [g 0])).IsChain G.Adj := by
    have c : ((List.range' 2 (m + 2)).map g).IsChain G.Adj :=
      List.isChain_map_of_isChain (R := fun a b => b = a + 1) g
        (fun a b h => by rw [h]; exact ga a) (List.isChain_range' 2 (m + 2) 1)
    have e : List.range' 2 (m + 2) = 2 :: (List.range' 3 m ++ [m + 3]) := by
      rw [List.range'_succ, List.range'_concat]; simp [add_comm]
    rw [e] at c
    simpa [T, g0] using c
  let L : Fin 3 → Fin 3 → List V := ![![[], [], T.reverse], ![[], [], []], ![T, [], []]]
  have chT' : (g 0 :: (T.reverse ++ [g 2])).IsChain G.Adj := by
    have := List.isChain_reverse.2 (chT.imp fun _ _ h => G.adj_comm _ _ |>.1 h)
    simpa using this
  have e01 : G.Adj (g 0) (g 1) := ga 0
  have e12 : G.Adj (g 1) (g 2) := ga 1
  suffices S : IsSubdiv K3 G ![g 0, g 1, g 2] L from HasSubdiv.isMinor ⟨_, _, S⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (have := gi (by omega) (by omega) h; omega)
  · intro h k _
    fin_cases h <;> fin_cases k <;> simp [L]
  · intro h k e
    fin_cases h <;> fin_cases k <;> first
      | exact (e.ne rfl).elim
      | simpa [full, L] using chT
      | simpa [full, L] using chT'
      | simpa [full, L] using e01
      | simpa [full, L] using e01.symm
      | simpa [full, L] using e12
      | simpa [full, L] using e12.symm
  · intro h k _
    fin_cases h <;> fin_cases k <;> simp [L, ndT]
  · intro h k _ j
    have o0 := out 0 (by omega)
    have o1 := out 1 (by omega)
    have o2 := out 2 (by omega)
    fin_cases h <;> fin_cases k <;> fin_cases j <;> simp [L, o0, o1, o2]
  · intro h k h' k' _ _ ne
    fin_cases h <;> fin_cases k <;> fin_cases h' <;> fin_cases k' <;> simp [L] at ne ⊢

/-- x.comb.wqo.paths-and-cycles.solution -/
theorem paths_and_cycles [Finite V] (G : SimpleGraph V) :
    (∀ (W : Type v) [Finite W] (H : SimpleGraph W), IsMinor H G →
      (InP G → InP H) ∧ (InQ G → InQ H)) ∧
    (InP G ↔ ¬ IsMinor K3 G ∧ ¬ IsMinor K13 G) ∧ (InQ G ↔ ¬ IsMinor K13 G) := by
  have q : InQ G ↔ ¬ IsMinor K13 G := by
    rw [inQ_iff]
    exact ⟨fun h m => star_not (step1 h m), fun h => not_not.1 fun n => h (star_minor n)⟩
  refine ⟨fun W _ H h => ⟨fun hP => ?_, fun hQ => ?_⟩, ?_, q⟩
  · rw [inP_iff] at hP ⊢
    exact ⟨step1 hP.1 h, step2 hP.2 h⟩
  · rw [inQ_iff] at hQ ⊢
    exact step1 hQ h
  · rw [inP_iff, ← q, inQ_iff, and_comm]
    refine and_congr_left fun _ => ⟨fun h m => triangle_not (step2 h m), fun h => ?_⟩
    exact not_not.1 fun n => h (triangle_minor n)

end Arche.Lessons.CombWqo.PathsAndCycles
