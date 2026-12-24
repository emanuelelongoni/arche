import Arche.Lessons.GraphMinors.SharedB

/-! Strong orientations: the theorem of Robbins. -/

namespace Arche.Lessons.GraphMinors.Robbins
open SimpleGraph SharedB Relation

variable {V : Type*} {G : SimpleGraph V}

/-- One of the two directions is chosen for each edge. -/
structure IsOrientation (G : SimpleGraph V) (o : V → V → Prop) : Prop where
  adj : ∀ u v, o u v → G.Adj u v
  total : ∀ u v, G.Adj u v → o u v ∨ o v u
  anti : ∀ u v, o u v → ¬ o v u

/-- For any two vertices there is a walk that passes each of its edges in the chosen direction. -/
def Strong (G : SimpleGraph V) (o : V → V → Prop) : Prop :=
  ∀ u v, ∃ p : G.Walk u v, ∀ d ∈ p.darts, o d.fst d.snd

/-- An edge whose removal leaves a graph that is not connected. -/
def Bridge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e}).Connected

lemma walk_of_rtg {o : V → V → Prop} (h : ∀ u v, o u v → G.Adj u v) {u v : V}
    (k : ReflTransGen o u v) : ∃ p : G.Walk u v, ∀ d ∈ p.darts, o d.fst d.snd := by
  induction k with
  | refl => exact ⟨.nil, by simp⟩
  | tail _ e ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.concat (h _ _ e), fun d hd => ?_⟩
    rw [Walk.darts_concat, List.concat_eq_append] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hp d hd
    · rw [List.mem_singleton.mp hd]; exact e

/-- No edge of a path begins at the vertex where the path ends. -/
lemma dart_fst_ne {u v : V} {p : G.Walk v u} (hp : p.IsPath) {d : G.Dart} (hd : d ∈ p.darts) :
    d.fst ≠ u := by
  intro e
  have h := hp.support_nodup
  rw [← p.map_fst_darts_append] at h
  exact List.disjoint_of_nodup_append h (List.mem_map_of_mem hd) (by simp [e])

/-- Step 1. A connected graph with a strong orientation has no bridge. -/
lemma step1 (hG : G.Connected) {o : V → V → Prop} (ho : IsOrientation G o) (hs : Strong G o)
    (e : Sym2 V) : ¬ Bridge G e := by
  classical
  rintro ⟨he, hn⟩
  apply hn
  -- the edge is oriented from `u` to `v`
  obtain ⟨u, v, huv, rfl⟩ : ∃ u v, o u v ∧ e = s(u, v) := by
    induction e with | _ u v =>
    rcases ho.total u v he with h | h
    · exact ⟨u, v, h, rfl⟩
    · exact ⟨v, u, h, Sym2.eq_swap⟩
  -- a path from `v` to `u` in the chosen directions; it does not use the edge
  obtain ⟨p, hp⟩ := hs v u
  have hq : s(u, v) ∉ p.bypass.edges := by
    intro h
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp h
    rcases (dart_edge_eq_mk'_iff' (d := d)).mp hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact dart_fst_ne p.bypass_isPath hd h1
    · exact ho.anti u v huv (h1 ▸ h2 ▸ hp d (p.darts_bypass_subset_darts hd))
  have hvu : (G.deleteEdges {s(u, v)}).Reachable v u :=
    ⟨p.bypass.toDeleteEdges _ fun e he h => hq (by rw [← Set.mem_singleton_iff.mp h]; exact he)⟩
  -- every walk that uses the edge can take this way instead
  have hall : ∀ a b, G.Walk a b → (G.deleteEdges {s(u, v)}).Reachable a b := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons a c b h w ih =>
      refine Reachable.trans ?_ ih
      by_cases hac : s(a, c) = s(u, v)
      · rcases Sym2.eq_iff.mp hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvu.symm
        · exact hvu
      · exact Adj.reachable (by rw [deleteEdges_adj]; exact ⟨h, hac⟩)
  have := hG.nonempty
  exact ⟨fun a b => (hG.preconnected a b).elim (hall a b)⟩

/-- A nonempty subgraph of `G` with vertex set `S` and with a strong orientation `o`; the edges of
the subgraph are those that are oriented by `o`. -/
structure Part (G : SimpleGraph V) (S : Set V) (o : V → V → Prop) : Prop where
  ne : S.Nonempty
  adj : ∀ u v, o u v → G.Adj u v
  anti : ∀ u v, o u v → ¬ o v u
  mem : ∀ u v, o u v → u ∈ S ∧ v ∈ S
  strong : ∀ u ∈ S, ∀ v ∈ S, ReflTransGen o u v

lemma along {o : V → V → Prop} {a b : V} (q : G.Walk a b) (h : ∀ d ∈ q.darts, o d.fst d.snd) :
    ∀ x ∈ q.support, ReflTransGen o a x ∧ ReflTransGen o x b := by
  induction q with
  | nil => intro x hx; obtain rfl : x = _ := by simpa using hx
           exact ⟨.refl, .refl⟩
  | @cons a w b k q ih =>
    have h1 : o a w := h ⟨(a, w), k⟩ (by simp)
    have ih := ih fun d hd => h d (by simp [hd])
    intro x hx
    rcases List.mem_cons.mp (by simpa using hx) with rfl | hx
    · exact ⟨.refl, .head h1 (ih w (by simp)).2⟩
    · exact ⟨.head h1 (ih x hx).1, (ih x hx).2⟩

/-- Step 2, one round trip: if `vw` is an edge that is not in the part, but `v` is, and `vw` is not
a bridge, the part can be enlarged. -/
lemma trip [Finite V] {S : Set V} {o : V → V → Prop} (h : Part G S o) {v w : V} (hv : v ∈ S)
    (hvw : G.Adj v w) (h1 : ¬ o v w) (h2 : ¬ o w v) (hb : ¬ Bridge G s(v, w)) :
    ∃ S' o', Part G S' o' ∧ S.ncard + {x : V × V | o x.1 x.2}.ncard <
      S'.ncard + {x : V × V | o' x.1 x.2}.ncard := by
  classical
  have hc : (G.deleteEdges {s(v, w)}).Connected := by
    by_contra hc; exact hb ⟨hvw, hc⟩
  -- a path from `w` to `v` without the edge, up to its first vertex `u` in `S`
  obtain ⟨p, hp, hpe⟩ : ∃ p : G.Walk w v, p.IsPath ∧ s(v, w) ∉ p.edges := by
    obtain ⟨p, hp⟩ := (hc.preconnected w v).exists_isPath
    refine ⟨p.mapLe (deleteEdges_le _), hp.mapLe _, fun he => ?_⟩
    rw [Walk.edges_mapLe_eq_edges] at he
    have := p.edges_subset_edgeSet he
    simp at this
  obtain ⟨u, hu, q, hq, -, hqe, hfirst⟩ := first_meet p hp hv
  have hqe' : s(v, w) ∉ q.edges := fun h => hpe (hqe h)
  let o' : V → V → Prop := fun x y => o x y ∨ (x = v ∧ y = w) ∨ ∃ d ∈ q.darts, d.fst = x ∧ d.snd = y
  have hmono : ∀ x y, ReflTransGen o x y → ReflTransGen o' x y := fun x y =>
    ReflTransGen.mono (fun _ _ h => Or.inl h) x y
  have hal := along (o := o') q fun d hd => Or.inr (Or.inr ⟨d, hd, rfl, rfl⟩)
  have hvw' : o' v w := Or.inr (Or.inl ⟨rfl, rfl⟩)
  -- from `v` one comes to each vertex, and from each vertex one can go on to `u`
  have hto : ∀ x ∈ S ∪ {x | x ∈ q.support}, ReflTransGen o' v x ∧ ReflTransGen o' x u := by
    rintro x (hx | hx)
    · exact ⟨hmono _ _ (h.strong v hv x hx), hmono _ _ (h.strong x hx u hu)⟩
    · exact ⟨.head hvw' (hal x hx).1, (hal x hx).2⟩
  -- the new edges are not in the part
  have hnew : ∀ d ∈ q.darts, ¬ (d.fst ∈ S ∧ d.snd ∈ S) := by
    rintro d hd ⟨h3, h4⟩
    have h5 := hfirst _ (q.dart_fst_mem_support_of_mem_darts hd) h3
    have h6 := hfirst _ (q.dart_snd_mem_support_of_mem_darts hd) h4
    exact d.adj.ne (h5.trans h6.symm)
  have hedge : ∀ d ∈ q.darts, s(v, w) ≠ s(d.fst, d.snd) := fun d hd e =>
    hqe' (e ▸ List.mem_map_of_mem (f := Dart.edge) hd)
  refine ⟨S ∪ {x | x ∈ q.support}, o', ⟨h.ne.mono Set.subset_union_left, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro x y (h3 | ⟨rfl, rfl⟩ | ⟨d, -, rfl, rfl⟩)
    · exact h.adj x y h3
    · exact hvw
    · exact d.adj
  · -- no edge gets both directions
    rintro x y (h3 | ⟨rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩) (h4 | ⟨h4, h5⟩ | ⟨d', hd', h4, h5⟩)
    · exact h.anti x y h3 h4
    · exact h2 (h4 ▸ h5 ▸ h3)
    · exact hnew d' hd' (by rw [h4, h5]; exact (h.mem x y h3).symm)
    · exact h2 h4
    · exact hvw.ne h5
    · exact hedge d' hd' (by rw [h4, h5]; exact Sym2.eq_swap)
    · exact hnew d hd (h.mem _ _ h4).symm
    · exact hedge d hd (by rw [h4, h5]; exact Sym2.eq_swap)
    · have hn : (q.darts.map Dart.edge).Nodup := hq.isTrail.edges_nodup
      have := List.inj_on_of_nodup_map hn hd hd'
        (show s(d.fst, d.snd) = s(d'.fst, d'.snd) by rw [h4, h5]; exact Sym2.eq_swap)
      exact d.adj.ne (by rw [← h5, ← this])
  · rintro x y (h3 | ⟨rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩)
    · exact ⟨Or.inl (h.mem x y h3).1, Or.inl (h.mem x y h3).2⟩
    · exact ⟨Or.inl hv, Or.inr q.start_mem_support⟩
    · exact ⟨Or.inr (q.dart_fst_mem_support_of_mem_darts hd),
        Or.inr (q.dart_snd_mem_support_of_mem_darts hd)⟩
  · intro x hx y hy
    exact ((hto x hx).2.trans (hmono _ _ (h.strong u hu v hv))).trans (hto y hy).1
  · refine add_lt_add_of_le_of_lt (Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _))
      (Set.ncard_lt_ncard ?_ (Set.toFinite _))
    exact (Set.ssubset_iff_of_subset fun x hx => Or.inl hx).mpr ⟨(v, w), hvw', h1⟩

/-- Step 2. A connected graph without a bridge has a strong orientation. -/
lemma step2 [Finite V] (hG : G.Connected) (hb : ∀ e, ¬ Bridge G e) :
    ∃ o, IsOrientation G o ∧ Strong G o := by
  obtain ⟨r⟩ := hG.nonempty
  -- a largest subgraph with a strong orientation; one vertex is an example
  obtain ⟨⟨S, o⟩, h, hmax⟩ := exists_max (fun x : Set V × (V → V → Prop) => Part G x.1 x.2)
    (fun x => x.1.ncard + {y : V × V | x.2 y.1 y.2}.ncard) (Nat.card V + Nat.card (V × V))
    (fun x _ => add_le_add (Set.ncard_le_card _) (Set.ncard_le_card _))
    ⟨({r}, fun _ _ => False), ⟨r, rfl⟩, by simp, by simp, by simp, by
      rintro _ rfl _ rfl; exact .refl⟩
  -- no edge of `G` with an end in `S` is missing
  have hall : ∀ v ∈ S, ∀ w, G.Adj v w → o v w ∨ o w v := by
    intro v hv w hvw
    by_contra! hn
    obtain ⟨S', o', h', hlt⟩ := trip h hv hvw hn.1 hn.2 (hb _)
    exact (hmax (S', o') h').not_gt hlt
  have hS : ∀ z, z ∈ S := by
    by_contra! hz
    obtain ⟨z, hz⟩ := hz
    obtain ⟨y, hy⟩ := h.ne
    obtain ⟨p⟩ := hG.preconnected y z
    obtain ⟨d, -, hv, hw⟩ := p.exists_boundary_dart S hy hz
    rcases hall _ hv _ d.adj with k | k
    · exact hw (h.mem _ _ k).2
    · exact hw (h.mem _ _ k).1
  exact ⟨o, ⟨h.adj, fun u v => hall u (hS u) v, h.anti⟩,
    fun u v => walk_of_rtg h.adj (h.strong u (hS u) v (hS v))⟩

/-- comb.minors.robbins.proof. A finite connected graph has a strong orientation if and only if it
has no bridge. The graph with one vertex has both properties, and a tree with at least two vertices
has neither. -/
theorem robbins [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    ((∃ o, IsOrientation G o ∧ Strong G o) ↔ ∀ e, ¬ Bridge G e) ∧
    (Nat.card V = 1 → (∃ o, IsOrientation G o ∧ Strong G o) ∧ ∀ e, ¬ Bridge G e) ∧
    (G.IsTree → 2 ≤ Nat.card V →
      (¬ ∃ o, IsOrientation G o ∧ Strong G o) ∧ ¬ ∀ e, ¬ Bridge G e) := by
  have main : (∃ o, IsOrientation G o ∧ Strong G o) ↔ ∀ e, ¬ Bridge G e :=
    ⟨fun ⟨o, h, k⟩ => step1 hG h k, step2 hG⟩
  refine ⟨main, fun h1 => ?_, fun hT h2 => ?_⟩
  · have : Subsingleton V := (Nat.card_eq_one_iff_unique.mp h1).1
    have hb : ∀ e, ¬ Bridge G e := by
      rintro e ⟨he, -⟩
      induction e with | _ x y => exact G.ne_of_adj he (Subsingleton.elim x y)
    exact ⟨main.mpr hb, hb⟩
  · rw [main, and_self]
    intro hb
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp h2
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hG.preconnected x y
    cases p with
    | nil => exact hxy rfl
    | @cons _ z _ h p =>
      refine hb s(x, z) ⟨h, fun hc => ?_⟩
      have := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h
      rw [isBridge_iff] at this
      exact this (hc.preconnected x z)

end Arche.Lessons.GraphMinors.Robbins
