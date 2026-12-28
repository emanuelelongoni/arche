import Mathlib

/-!
Certificates for claims of the reading on dimension (batch P3082B04).

For the two claims about spanning trees a finite graph is taken in the general sense: parallel
edges and loops are allowed. It is given by a map `ends` from edges to unordered pairs of vertices.
A spanning tree is a set of edges that joins all vertices and stops doing so when any one of its
edges is taken away. `isTree_iff` shows that for simple graphs this is Mathlib's notion of a tree.
-/

namespace Arche.Lessons.Claims.P3082B04

open scoped Classical

section Graph

variable {V E : Type*} [DecidableEq E] (ends : E → Sym2 V)

/-- `x` and `y` are joined by a path of edges from `F`. -/
def Reach (F : Finset E) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ e ∈ F, ends e = s(a, b)) x y

/-- A spanning tree: all vertices are joined, and no edge can be left out. -/
def STree (F : Finset E) : Prop :=
  (∀ x y, Reach ends F x y) ∧ ∀ e ∈ F, ¬ ∀ x y, Reach ends (F.erase e) x y

variable {ends}

lemma Reach.refl (F : Finset E) (x : V) : Reach ends F x x := Relation.ReflTransGen.refl

lemma Reach.trans {F : Finset E} {x y z : V} (h : Reach ends F x y) (h' : Reach ends F y z) :
    Reach ends F x z := Relation.ReflTransGen.trans h h'

lemma Reach.symm {F : Finset E} {x y : V} (h : Reach ends F x y) : Reach ends F y x := by
  unfold Reach at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
      obtain ⟨e, he, h⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e, he, h.trans Sym2.eq_swap⟩ ih

lemma Reach.mono {F G : Finset E} (hFG : F ⊆ G) {x y : V} (h : Reach ends F x y) :
    Reach ends G x y :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, h'⟩ => ⟨e, hFG he, h'⟩) _ _ h

lemma Reach.edge {F : Finset E} {e : E} (he : e ∈ F) {a b : V} (h : ends e = s(a, b)) :
    Reach ends F a b := Relation.ReflTransGen.single ⟨e, he, h⟩

lemma reach_insert {F : Finset E} {u : E} {c d x y : V} (hu : ends u = s(c, d)) :
    Reach ends (insert u F) x y ↔
      Reach ends F x y ∨ (Reach ends F x c ∧ Reach ends F d y) ∨
        (Reach ends F x d ∧ Reach ends F c y) := by
  constructor
  · intro h
    unfold Reach at h
    induction h with
    | refl => exact Or.inl (Reach.refl _ _)
    | @tail y z _ hyz ih =>
      obtain ⟨e, he, h⟩ := hyz
      rcases Finset.mem_insert.1 he with rfl | he
      · rw [hu] at h
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, Reach.refl _ _⟩)
          · exact Or.inr (Or.inl ⟨h1, Reach.refl _ _⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, Reach.refl _ _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Reach.refl _ _⟩)
      · have s : Reach ends F y z := Reach.edge he h
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.trans s)
        · exact Or.inr (Or.inl ⟨h1, h2.trans s⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans s⟩)
  · have m : ∀ {p q : V}, Reach ends F p q → Reach ends (insert u F) p q :=
      fun h => h.mono (Finset.subset_insert _ _)
    have s : Reach ends (insert u F) c d := Reach.edge (Finset.mem_insert_self _ _) hu
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact m h
    · exact (m h1).trans (s.trans (m h2))
    · exact (m h1).trans (s.symm.trans (m h2))

lemma ends_eq (e : E) : ∃ a b, ends e = s(a, b) := by
  have : ∀ z : Sym2 V, ∃ a b, z = s(a, b) := fun z => Sym2.ind (fun a b => ⟨a, b, rfl⟩) z
  exact this _

/-- If all edges of `G` have joined ends in `F`, then `F` joins whatever `G` joins. -/
lemma Reach.of_edges {F G : Finset E} (h : ∀ e ∈ G, ∀ a b, ends e = s(a, b) → Reach ends F a b)
    {x y : V} (hxy : Reach ends G x y) : Reach ends F x y := by
  unfold Reach at hxy
  induction hxy with
  | refl => exact Reach.refl _ _
  | tail _ hbc ih =>
      obtain ⟨e, he, h'⟩ := hbc
      exact ih.trans (h e he _ _ h')

lemma STree.bridge {F : Finset E} (hF : STree ends F) {e : E} (he : e ∈ F) {a b : V}
    (hab : ends e = s(a, b)) : ¬ Reach ends (F.erase e) a b := by
  intro h
  refine hF.2 e he fun x y => Reach.of_edges (fun f hf p q hpq => ?_) (hF.1 x y)
  by_cases hfe : f = e
  · subst hfe
    rw [hab] at hpq
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · exact Reach.edge (Finset.mem_erase.2 ⟨hfe, hf⟩) hpq

/-- Exchange along a given edge `t` whose ends are separated by removing `s`. -/
lemma STree.swap {S : Finset E} (hS : STree ends S) {s t : E} (hs : s ∈ S) {c d : V}
    (ht : ends t = s(c, d)) (hcd : ¬ Reach ends (S.erase s) c d) :
    STree ends (insert t (S.erase s)) := by
  obtain ⟨a, b, hab⟩ := ends_eq (ends := ends) s
  have hnab := hS.bridge hs hab
  set H0 := S.erase s with hH0
  have two : ∀ x, Reach ends H0 x a ∨ Reach ends H0 x b := by
    intro x
    have := hS.1 x a
    rw [← Finset.insert_erase hs, reach_insert hab] at this
    rcases this with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  have hjoin : Reach ends (insert t H0) a b := by
    have m : ∀ {p q : V}, Reach ends H0 p q → Reach ends (insert t H0) p q :=
      fun h => h.mono (Finset.subset_insert _ _)
    have st : Reach ends (insert t H0) c d := Reach.edge (Finset.mem_insert_self _ _) ht
    rcases two c with hc | hc <;> rcases two d with hd | hd
    · exact absurd (hc.trans hd.symm) hcd
    · exact (m hc.symm).trans (st.trans (m hd))
    · exact (m hd.symm).trans (st.symm.trans (m hc))
    · exact absurd (hc.trans hd.symm) hcd
  constructor
  · have toa : ∀ x, Reach ends (insert t H0) x a := by
      intro x
      rcases two x with h | h
      · exact h.mono (Finset.subset_insert _ _)
      · exact (h.mono (Finset.subset_insert _ _)).trans hjoin.symm
    exact fun x y => (toa x).trans (toa y).symm
  · intro e he hcon
    by_cases het : e = t
    · subst het
      refine hcd ((hcon c d).mono fun f hf => ?_)
      rw [Finset.mem_erase, Finset.mem_insert] at hf
      exact hf.2.resolve_left hf.1
    · have heH : e ∈ H0 := (Finset.mem_insert.1 he).resolve_left het
      have hes : e ≠ s := (Finset.mem_erase.1 heH).1
      have heS : e ∈ S := (Finset.mem_erase.1 heH).2
      set H := H0.erase e with hH
      have hsub : H ⊆ H0 := Finset.erase_subset _ _
      have e1 : (insert t H0).erase e = insert t H :=
        Finset.erase_insert_of_ne (Ne.symm het)
      rw [e1] at hcon
      have two' : ∀ x, Reach ends H x c ∨ Reach ends H x d := by
        intro x
        have := hcon x c
        rw [reach_insert ht] at this
        rcases this with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      have hsH : insert s H = S.erase e := by
        rw [hH, hH0]
        ext f
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨h1, _, h3⟩)
          · exact ⟨hes.symm, hs⟩
          · exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩
          by_cases hfs : f = s
          · exact Or.inl hfs
          · exact Or.inr ⟨h1, hfs, h2⟩
      refine hS.2 e heS ?_
      rw [← hsH]
      have m : ∀ {p q : V}, Reach ends H p q → Reach ends (insert s H) p q :=
        fun h => h.mono (Finset.subset_insert _ _)
      have sab : Reach ends (insert s H) a b := Reach.edge (Finset.mem_insert_self _ _) hab
      have key : Reach ends (insert s H) c d := by
        rcases two' a with ha | ha <;> rcases two' b with hb | hb
        · exact absurd ((ha.trans hb.symm).mono hsub) hnab
        · exact (m ha.symm).trans (sab.trans (m hb))
        · exact (m hb.symm).trans (sab.symm.trans (m ha))
        · exact absurd ((ha.trans hb.symm).mono hsub) hnab
      have toc : ∀ x, Reach ends (insert s H) x c := by
        intro x
        rcases two' x with h | h
        · exact m h
        · exact (m h).trans key.symm
      exact fun x y => (toc x).trans (toc y).symm

lemma STree.exchange {S T : Finset E} (hS : STree ends S) (hT : STree ends T) {s : E}
    (hs : s ∈ S) : ∃ t ∈ T, (∀ c d, ends t = s(c, d) → ¬ Reach ends (S.erase s) c d) ∧
      STree ends (insert t (S.erase s)) := by
  have : ∃ t ∈ T, ∃ c d, ends t = s(c, d) ∧ ¬ Reach ends (S.erase s) c d := by
    by_contra h
    push Not at h
    exact hS.2 s hs fun x y => Reach.of_edges (fun e he a b hab => h e he a b hab) (hT.1 x y)
  obtain ⟨t, htT, c, d, ht, hcd⟩ := this
  refine ⟨t, htT, fun c' d' h' hr => ?_, hS.swap hs ht hcd⟩
  rw [ht] at h'
  rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcd hr
  · exact hcd hr.symm

/-- The other direction: an edge `t` of `S` outside `T` can be put into `T`. -/
lemma STree.exchange_in {S T : Finset E} (hS : STree ends S) (hT : STree ends T) {t : E}
    (htS : t ∈ S) (htT : t ∉ T) : ∃ u ∈ T, u ∉ S ∧ STree ends (insert t (T.erase u)) := by
  obtain ⟨a, b, hab⟩ := ends_eq (ends := ends) t
  have hne : (T.powerset.filter fun F => Reach ends F a b).Nonempty :=
    ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, hT.1 a b⟩⟩
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  have : ∃ u ∈ F, u ∉ S := by
    by_contra h
    push Not at h
    refine hS.bridge htS hab (hF.2.mono fun f hf => Finset.mem_erase.2 ⟨?_, h f hf⟩)
    rintro rfl
    exact htT (hF.1 hf)
  obtain ⟨u, huF, huS⟩ := this
  have huT := hF.1 huF
  refine ⟨u, huT, huS, hT.swap huT hab fun hr => ?_⟩
  obtain ⟨c, d, hu⟩ := ends_eq (ends := ends) u
  have hnot : ¬ Reach ends (F.erase u) a b := by
    intro h
    have := hmin (F.erase u) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hF.1), h⟩)
    exact absurd this (not_le.2 (Finset.card_erase_lt_of_mem huF))
  have h2 := hF.2
  rw [← Finset.insert_erase huF, reach_insert hu] at h2
  have hsub : F.erase u ⊆ T.erase u := Finset.erase_subset_erase _ hF.1
  refine hT.bridge huT hu ?_
  rcases h2 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h hnot
  · exact (h1.mono hsub).symm.trans (hr.trans (h2.mono hsub).symm)
  · exact (h2.mono hsub).trans (hr.symm.trans (h1.mono hsub))

/-- For a simple graph, `STree` with every pair as a possible edge is Mathlib's `IsTree`. -/
lemma isTree_iff {W : Type*} [Nonempty W] [Fintype W] (F : Finset (Sym2 W))
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    STree (id : Sym2 W → Sym2 W) F ↔ (SimpleGraph.fromEdgeSet (F : Set (Sym2 W))).IsTree := by
  have key : ∀ G : Finset (Sym2 W), ∀ x y : W,
      Reach id G x y ↔ (SimpleGraph.fromEdgeSet (G : Set (Sym2 W))).Reachable x y := by
    intro G x y
    rw [SimpleGraph.reachable_iff_reflTransGen]
    constructor
    · intro h
      unfold Reach at h
      induction h with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        obtain ⟨e, he, h⟩ := hbc
        by_cases hbc' : b = c
        · exact hbc' ▸ ih
        · refine ih.tail ?_
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨by simpa [← show e = s(b, c) from h] using he, hbc'⟩
    · intro h
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      exact ⟨s(a, b), by simpa using hab.1, rfl⟩
  have conn : ∀ G : Finset (Sym2 W), (∀ x y, Reach id G x y) ↔
      (SimpleGraph.fromEdgeSet (G : Set (Sym2 W))).Connected := by
    intro G
    rw [SimpleGraph.connected_iff]
    simp only [SimpleGraph.Preconnected, key, and_iff_left (inferInstance : Nonempty W)]
  rw [SimpleGraph.isTree_iff, STree, conn, SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  refine and_congr_right fun hc => ⟨fun h v w hvw => ?_, fun h e => ?_⟩
  · rw [SimpleGraph.fromEdgeSet_adj] at hvw
    have hm : s(v, w) ∈ F := by simpa using hvw.1
    rw [SimpleGraph.isBridge_iff]
    intro hr
    have hST : STree (id : Sym2 W → Sym2 W) F := ⟨(conn F).2 hc, h⟩
    refine hST.bridge hm rfl ((key _ _ _).2 ?_)
    simpa only [SimpleGraph.deleteEdges, SimpleGraph.fromEdgeSet_sdiff, Finset.coe_erase] using hr
  · induction e using Sym2.ind with
    | _ v w =>
      intro he hcon
      have hadj : (SimpleGraph.fromEdgeSet (F : Set (Sym2 W))).Adj v w := by
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨by simpa using he, fun h' => hF _ he h'⟩
      have hb := h hadj
      rw [SimpleGraph.isBridge_iff] at hb
      apply hb
      have := (key _ _ _).1 (hcon v w)
      simpa only [SimpleGraph.deleteEdges, SimpleGraph.fromEdgeSet_sdiff, Finset.coe_erase]
        using this

/-- `repair-a-tree` -/
theorem repair_a_tree [Finite V] {S T : Finset E} (hS : STree ends S) (hT : STree ends T)
    {s : E} (hs : s ∈ S) : ∃ t ∈ T, STree ends (insert t (S.erase s)) := by
  obtain ⟨t, ht, _, h⟩ := hS.exchange hT hs
  exact ⟨t, ht, h⟩

variable (ends) in
mutual
/-- The position with `R` the edges still there and `X` the fixed ones, the cutter to move, is won
by the one who fixes: the path exists already, or the cutter has a move and after every move the
position is won with an answer. -/
inductive GlueWins (A B : V) : Finset E → Finset E → Prop
  | done {R X : Finset E} : Reach ends X A B → GlueWins A B R X
  | step {R X : Finset E} : (R \ X).Nonempty →
      (∀ s ∈ R \ X, GlueAnswer A B (R.erase s) X) → GlueWins A B R X

/-- The same with the fixer to move: some edge that is there and not yet fixed can be fixed so
that the position is won. -/
inductive GlueAnswer (A B : V) : Finset E → Finset E → Prop
  | fix {R X : Finset E} (t : E) : t ∈ R → t ∉ X → GlueWins A B R (insert t X) → GlueAnswer A B R X
end

lemma glue_inv (A B : V) : ∀ n (R S T : Finset E), (R \ (S ∩ T)).card = n →
    STree ends S → STree ends T → S ⊆ R → T ⊆ R → GlueWins ends A B R (S ∩ T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R S T hn hS hT hSR hTR
    by_cases hAB : Reach ends (S ∩ T) A B
    · exact .done hAB
    have hSX : ¬ S ⊆ S ∩ T := fun h => hAB ((hS.1 A B).mono h)
    obtain ⟨w, hwS, hwX⟩ := Finset.not_subset.1 hSX
    refine .step ⟨w, Finset.mem_sdiff.2 ⟨hSR hwS, hwX⟩⟩ fun s hs => ?_
    rw [Finset.mem_sdiff] at hs
    obtain ⟨hsR, hsX⟩ := hs
    -- it is enough to find the answer together with two new trees
    suffices h : ∃ t ∈ R.erase s, t ∉ S ∩ T ∧ ∃ S' T' : Finset E, STree ends S' ∧ STree ends T' ∧
        S' ⊆ R.erase s ∧ T' ⊆ R.erase s ∧ S' ∩ T' = insert t (S ∩ T) by
      obtain ⟨t, ht, htX, S', T', hS', hT', h1, h2, h3⟩ := h
      refine .fix t ht htX ?_
      rw [← h3]
      refine ih _ ?_ _ _ _ rfl hS' hT' h1 h2
      rw [h3, ← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨s, ?_, ?_⟩)
      · intro f hf
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or] at hf
        exact Finset.mem_sdiff.2 ⟨hf.1.2, hf.2.2⟩
      · exact Finset.mem_sdiff.2 ⟨hsR, hsX⟩
      · simp
    -- repairing one tree with an edge of the other
    have repair : ∀ S T : Finset E, STree ends S → STree ends T → S ⊆ R → T ⊆ R → s ∈ S →
        s ∉ T → ∃ t ∈ R.erase s, t ∉ S ∩ T ∧ t ∈ T ∧
          STree ends (insert t (S.erase s)) ∧ insert t (S.erase s) ⊆ R.erase s ∧
          T ⊆ R.erase s ∧ insert t (S.erase s) ∩ T = insert t (S ∩ T) := by
      intro S T hS hT hSR hTR hsS hsT
      obtain ⟨t, htT, hsep, htree⟩ := hS.exchange hT hsS
      have hts : t ≠ s := fun h => hsT (h ▸ htT)
      have htS : t ∉ S := by
        intro h
        obtain ⟨c, d, hcd⟩ := ends_eq (ends := ends) t
        exact hsep c d hcd (Reach.edge (Finset.mem_erase.2 ⟨hts, h⟩) hcd)
      have htR : t ∈ R.erase s := Finset.mem_erase.2 ⟨hts, hTR htT⟩
      refine ⟨t, htR, fun h => htS (Finset.mem_inter.1 h).1, htT, htree, ?_, ?_, ?_⟩
      · exact Finset.insert_subset htR (Finset.erase_subset_erase _ hSR)
      · exact fun f hf => Finset.mem_erase.2 ⟨fun h => hsT (h ▸ hf), hTR hf⟩
      · ext f
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h | ⟨_, h⟩, hfT⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, hfT⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, htT⟩
          · exact ⟨Or.inr ⟨fun h => hsT (h ▸ h2), h1⟩, h2⟩
    by_cases hsS : s ∈ S
    · have hsT : s ∉ T := fun h => hsX (Finset.mem_inter.2 ⟨hsS, h⟩)
      obtain ⟨t, h1, h2, _, h3, h4, h5, h6⟩ := repair S T hS hT hSR hTR hsS hsT
      exact ⟨t, h1, h2, _, T, h3, hT, h4, h5, h6⟩
    by_cases hsT : s ∈ T
    · obtain ⟨t, h1, h2, _, h3, h4, h5, h6⟩ := repair T S hT hS hTR hSR hsT hsS
      refine ⟨t, h1, by rwa [Finset.inter_comm], S, _, hS, h3, h5, h4, ?_⟩
      rw [Finset.inter_comm, h6, Finset.inter_comm]
    · have hwT : w ∉ T := fun h => hwX (Finset.mem_inter.2 ⟨hwS, h⟩)
      obtain ⟨u, huT, huS, htree⟩ := hS.exchange_in hT hwS hwT
      have hws : w ≠ s := fun h => hsS (h ▸ hwS)
      have hwR : w ∈ R.erase s := Finset.mem_erase.2 ⟨hws, hSR hwS⟩
      refine ⟨w, hwR, hwX, S, _, hS, htree,
        fun f hf => Finset.mem_erase.2 ⟨fun h => hsS (h ▸ hf), hSR hf⟩, ?_, ?_⟩
      · refine Finset.insert_subset hwR fun f hf => ?_
        have hfT := (Finset.mem_erase.1 hf).2
        exact Finset.mem_erase.2 ⟨fun h => hsT (h ▸ hfT), hTR hfT⟩
      · ext f
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hfS, h | ⟨_, h⟩⟩
          · exact Or.inl h
          · exact Or.inr ⟨hfS, h⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hwS, Or.inl rfl⟩
          · exact ⟨h1, Or.inr ⟨fun h => huS (h ▸ h1), h2⟩⟩

/-- `glue-wins` -/
theorem glue_wins [Finite V] [Fintype E] (A B : V) (_hAB : A ≠ B) {S T : Finset E}
    (hS : STree ends S) (hT : STree ends T) (hd : Disjoint S T) :
    GlueWins ends A B Finset.univ ∅ := by
  have := glue_inv (ends := ends) A B _ Finset.univ S T rfl hS hT (Finset.subset_univ _)
    (Finset.subset_univ _)
  rwa [Finset.disjoint_iff_inter_eq_empty.1 hd] at this

end Graph

section Roads

variable {n : ℕ}

/-- The vector `e_i + e_j` of the edge `ij`. -/
def road : Sym2 (Fin n) → (Fin n → ZMod 2) :=
  Sym2.lift ⟨fun i j => Pi.single i 1 + Pi.single j 1, fun _ _ => add_comm _ _⟩

lemma road_mk (i j : Fin n) : road s(i, j) = Pi.single i 1 + Pi.single j 1 := rfl

lemma add_self_vec (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero _

lemma walk_sum (G : SimpleGraph (Fin n)) {u v : Fin n} (w : G.Walk u v) :
    (w.edges.map road).sum = Pi.single u 1 + Pi.single v 1 := by
  induction w with
  | nil => simp [add_self_vec]
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, ih, road_mk, add_assoc,
      ← add_assoc (Pi.single b (1 : ZMod 2) : Fin n → ZMod 2), add_self_vec, zero_add]

/-- `independent-roads` -/
theorem independent_roads (G : SimpleGraph (Fin n)) :
    LinearIndependent (ZMod 2) (fun e : G.edgeSet => road e.1) ↔ G.IsAcyclic := by
  constructor
  · intro hli v c hc
    have hsum := walk_sum G c
    rw [add_self_vec] at hsum
    have hnd : c.edges.Nodup := hc.isTrail.edges_nodup
    have hne : c.edges ≠ [] := by
      intro h
      exact hc.not_nil (SimpleGraph.Walk.edges_eq_nil.1 h)
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    set F : Finset G.edgeSet := Finset.univ.filter fun f => f.1 ∈ c.edges with hF
    have himg : F.image Subtype.val = c.edges.toFinset := by
      ext f
      simp only [hF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · exact fun h => ⟨⟨f, c.edges_subset_edgeSet h⟩, h, rfl⟩
    have h0 : ∑ f ∈ F, (1 : ZMod 2) • road f.1 = 0 := by
      simp only [one_smul]
      rw [← Finset.sum_image (f := road) Subtype.val_injective.injOn, himg,
        List.sum_toFinset _ hnd, hsum]
    have := linearIndependent_iff'.1 hli F (fun _ => 1) h0 ⟨e, c.edges_subset_edgeSet he⟩
      (by simp [hF, he])
    exact one_ne_zero this
  · intro hac
    rw [Fintype.linearIndependent_iff]
    rintro g hg ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hac hab
      rw [SimpleGraph.isBridge_iff] at hbr
      set H := G.deleteEdges {s(a, b)} with hH
      set C : Finset (Fin n) := Finset.univ.filter fun x => H.Reachable a x with hC
      let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ i ∈ C, LinearMap.proj i
      have hφ : ∀ x, φ (Pi.single x 1) = if x ∈ C then 1 else 0 := by
        intro x
        simp only [φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
        exact Finset.sum_pi_single' _ _ _
      have haC : a ∈ C := by simp [hC]
      have hbC : b ∉ C := by simpa [hC] using hbr
      have hf : ∀ f : G.edgeSet, φ (road f.1) = if f = ⟨s(a, b), he⟩ then 1 else 0 := by
        rintro ⟨f, hf⟩
        induction f using Sym2.ind with
        | _ i j =>
          rw [road_mk, map_add, hφ, hφ]
          by_cases h : s(i, j) = s(a, b)
          · rw [if_pos (Subtype.ext h)]
            rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [haC, hbC]
            · simp [haC, hbC]
          · rw [if_neg (fun h' => h (congrArg Subtype.val h'))]
            have hij : H.Adj i j := by
              rw [hH, SimpleGraph.deleteEdges_adj]
              exact ⟨hf, by simpa using h⟩
            have : i ∈ C ↔ j ∈ C := by
              simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun r => r.trans hij.reachable, fun r => r.trans hij.symm.reachable⟩
            by_cases hi : i ∈ C
            · rw [if_pos hi, if_pos (this.1 hi)]
              exact CharTwo.add_self_eq_zero _
            · rw [if_neg hi, if_neg (mt this.2 hi), add_zero]
      have := congrArg φ hg
      simpa only [map_sum, map_smul, hf, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] using this

end Roads

section Greedy

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] (v : ι → M) (p : ι → ℝ)

/-- Take `i` if its vector is not a combination of those taken before. -/
noncomputable def take (g : List ι) (i : ι) : List ι :=
  if v i ∈ Submodule.span K (v '' {j | j ∈ g}) then g else g ++ [i]

/-- The greedy choice along the list `l`. -/
noncomputable def greedy (l : List ι) : List ι := l.foldl (take (K := K) v) []

lemma greedy_spec (l : List ι) (hnd : l.Nodup) (hs : l.Pairwise fun i j => p i ≤ p j) :
    (greedy (K := K) v l).Sublist l ∧ LinearIndepOn K v {j | j ∈ greedy (K := K) v l} ∧
      ∀ i ∈ l, v i ∈ Submodule.span K (v '' {j | j ∈ greedy (K := K) v l ∧ p j ≤ p i}) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [greedy], ?_, by simp⟩
    have : {j : ι | j ∈ greedy (K := K) v []} = ∅ := by simp [greedy]
    rw [this]
    exact linearIndepOn_empty K v
  | append_singleton l x ih =>
    rw [List.nodup_append] at hnd
    rw [List.pairwise_append] at hs
    obtain ⟨hsub, hli, hsp⟩ := ih hnd.1 hs.1
    have hstep : greedy (K := K) v (l ++ [x]) = take (K := K) v (greedy (K := K) v l) x := by
      simp [greedy, List.foldl_append]
    set g := greedy (K := K) v l with hg
    have hxl : x ∉ l := fun h => hnd.2.2 x h x (by simp) rfl
    have hle : ∀ j ∈ g, p j ≤ p x := fun j hj => hs.2.2 j (hsub.subset hj) x (by simp)
    have mono : ∀ (g' : List ι), (∀ j ∈ g, j ∈ g') → ∀ i ∈ l,
        v i ∈ Submodule.span K (v '' {j | j ∈ g' ∧ p j ≤ p i}) := by
      intro g' h i hi
      refine Submodule.span_mono (Set.image_mono ?_) (hsp i hi)
      exact fun j hj => ⟨h j hj.1, hj.2⟩
    rw [hstep]
    unfold take
    split_ifs with hx
    · refine ⟨hsub.trans (List.sublist_append_left _ _), hli, fun i hi => ?_⟩
      rcases List.mem_append.1 hi with hi | hi
      · exact mono g (fun _ h => h) i hi
      · obtain rfl := List.mem_singleton.1 hi
        have : {j | j ∈ g ∧ p j ≤ p i} = {j | j ∈ g} := by
          ext j
          exact ⟨fun h => h.1, fun h => ⟨h, hle j h⟩⟩
        rwa [this]
    · have hxg : x ∉ {j | j ∈ g} := fun h => hxl (hsub.subset h)
      have hset : {j | j ∈ g ++ [x]} = insert x {j | j ∈ g} := by
        ext j
        simp [or_comm]
      refine ⟨hsub.append (List.Sublist.refl _), ?_, fun i hi => ?_⟩
      · rw [hset, linearIndepOn_insert hxg]
        exact ⟨hli, hx⟩
      rcases List.mem_append.1 hi with hi | hi
      · exact mono _ (fun _ h => List.mem_append_left _ h) i hi
      · obtain rfl := List.mem_singleton.1 hi
        exact Submodule.subset_span ⟨i, ⟨by simp, le_rfl⟩, rfl⟩

/-- `greedy-in-every-place` -/
theorem greedy_in_every_place (n : ℕ) (_hn : 1 ≤ n) (hsp : Submodule.span K (Set.range v) = ⊤)
    (hdim : Module.finrank K M = n) (l : List ι) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    (hs : l.Pairwise fun i j => p i ≤ p j) :
    ∃ g : Fin n → ι, List.ofFn g = greedy (K := K) v l ∧
      LinearIndependent K (fun k => v (g k)) ∧
      Submodule.span K (Set.range fun k => v (g k)) = ⊤ ∧ Monotone (fun k => p (g k)) ∧
      ∀ t : Fin n → ι, LinearIndependent K (fun k => v (t k)) →
        Submodule.span K (Set.range fun k => v (t k)) = ⊤ → Monotone (fun k => p (t k)) →
        ∀ k, p (g k) ≤ p (t k) := by
  obtain ⟨hsub, hli, hspan⟩ := greedy_spec (K := K) v p l hnd hs
  set L := greedy (K := K) v l with hL
  have hLnd : L.Nodup := hnd.sublist hsub
  have hLs : L.Pairwise fun i j => p i ≤ p j := hs.sublist hsub
  have hrange : Set.range (fun k : Fin L.length => v L[k]) = v '' {j | j ∈ L} := by
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨L[k], List.getElem_mem _, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hj
      exact ⟨⟨k, hk⟩, rfl⟩
  have htop : Submodule.span K (v '' {j | j ∈ L}) = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_mono
      (Set.image_mono (show {j | j ∈ L ∧ p j ≤ p i} ⊆ {j | j ∈ L} from fun j hj => hj.1))
      (hspan i (hall i))
  have hliL : LinearIndependent K (fun k : Fin L.length => v L[k]) := by
    have hinj : Function.Injective
        (fun k : Fin L.length => (⟨L[k], List.getElem_mem _⟩ : {j | j ∈ L})) := by
      intro a b h
      have := congrArg Subtype.val h
      exact Fin.ext ((hLnd.getElem_inj_iff).1 this)
    exact (show LinearIndependent K (fun x : {j | j ∈ L} => v x) from hli).comp _ hinj
  have hlen : L.length = n := by
    have h1 := finrank_span_eq_card hliL
    rw [hrange, htop, finrank_top, hdim, Fintype.card_fin] at h1
    exact h1.symm
  subst hlen
  refine ⟨fun k => L[k], List.ofFn_getElem, hliL, by rw [hrange, htop], ?_, ?_⟩
  · intro a b hab
    rcases hab.lt_or_eq with h | h
    · exact List.pairwise_iff_getElem.1 hLs a.1 b.1 a.2 b.2 h
    · rw [h]
  · intro t ht _ htm k
    by_contra hlt
    rw [not_le] at hlt
    set W := Submodule.span K (Set.range fun m : Fin k.1 => v (L[m.1]'(m.2.trans k.2))) with hW
    have hin : ∀ m : Fin (k.1 + 1), v (t ⟨m.1, lt_of_lt_of_le m.2 k.2⟩) ∈ W := by
      intro m
      have hm : p (t ⟨m.1, lt_of_lt_of_le m.2 k.2⟩) < p L[k] :=
        lt_of_le_of_lt (htm (show (⟨m.1, lt_of_lt_of_le m.2 k.2⟩ : Fin L.length) ≤ k from
          Fin.le_def.2 (Nat.le_of_lt_succ m.2))) hlt
      refine Submodule.span_le.2 ?_ (hspan _ (hall (t ⟨m.1, lt_of_lt_of_le m.2 k.2⟩)))
      rintro _ ⟨j, ⟨hj, hpj⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hj
      have hik : i < k.1 := by
        by_contra h
        rw [not_lt] at h
        have : p L[k] ≤ p L[i] := by
          rcases h.lt_or_eq with h | h
          · exact List.pairwise_iff_getElem.1 hLs k.1 i k.2 hi h
          · simp [← h]
        exact absurd (lt_of_le_of_lt (this.trans hpj) hm) (lt_irrefl _)
      exact Submodule.subset_span ⟨⟨i, hik⟩, rfl⟩
    have hli' : LinearIndependent K (fun m : Fin (k.1 + 1) =>
        (⟨v (t ⟨m.1, lt_of_lt_of_le m.2 k.2⟩), hin m⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      refine ht.comp (fun m : Fin (k.1 + 1) => (⟨m.1, lt_of_lt_of_le m.2 k.2⟩ : Fin L.length))
        fun a b h => ?_
      simp only [Fin.mk.injEq] at h
      exact Fin.ext h
    have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
    have h1 := hli'.fintype_card_le_finrank
    have h2 : Module.finrank K W ≤ k.1 := by
      have := finrank_range_le_card (R := K) (fun m : Fin k.1 => v (L[m.1]'(m.2.trans k.2)))
      rwa [Fintype.card_fin] at this
    rw [Fintype.card_fin] at h1
    omega

end Greedy

section Lines28

/-- The vector with `3` at the places of `s` and `-1` elsewhere. -/
def w28 (s : Finset (Fin 8)) : Fin 8 → ℝ := fun i => if i ∈ s then 3 else -1

lemma w28_dot (s t : Finset (Fin 8)) (hs : s.card = 2) (ht : t.card = 2) :
    ∑ i, w28 s i * w28 t i = 16 * ((s ∩ t).card : ℝ) - 8 := by
  have h : ∀ i, w28 s i * w28 t i =
      16 * (if i ∈ s ∩ t then 1 else 0) - 4 * (if i ∈ s then 1 else 0)
        - 4 * (if i ∈ t then 1 else 0) + 1 := by
    intro i
    simp only [w28, Finset.mem_inter]
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [h1, h2] <;> norm_num
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hs, ht]
  norm_num

/-- `twenty-eight-lines` -/
theorem twenty_eight_lines :
    Fintype.card {s : Finset (Fin 8) // s.card = 2} = 28 ∧
    Function.Injective (fun s : {s : Finset (Fin 8) // s.card = 2} => w28 s.1) ∧
    (∀ u : Fin 8 → ℝ, u ∈ Set.range (fun s : {s : Finset (Fin 8) // s.card = 2} => w28 s.1) ↔
      ∃ i j, i ≠ j ∧ u = fun k => if k = i ∨ k = j then 3 else -1) ∧
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun s : {s : Finset (Fin 8) // s.card = 2} => w28 s.1)) = 7 ∧
    (∀ s t : {s : Finset (Fin 8) // s.card = 2}, s ≠ t →
      (∀ c : ℝ, w28 s.1 ≠ c • w28 t.1) ∧
      |∑ i, w28 s.1 i * w28 t.1 i| /
        (Real.sqrt (∑ i, w28 s.1 i * w28 s.1 i) * Real.sqrt (∑ i, w28 t.1 i * w28 t.1 i))
        = 1 / 3) := by
  have inj : Function.Injective (fun s : {s : Finset (Fin 8) // s.card = 2} => w28 s.1) := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    refine Subtype.ext (Finset.ext fun i => ?_)
    have := congrFun h i
    simp only [w28] at this
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp [h1, h2] at this ⊢ <;> norm_num at this
  have selfdot : ∀ s : {s : Finset (Fin 8) // s.card = 2}, ∑ i, w28 s.1 i * w28 s.1 i = 24 := by
    intro s
    rw [w28_dot _ _ s.2 s.2, Finset.inter_self, s.2]
    norm_num
  have other : ∀ s t : {s : Finset (Fin 8) // s.card = 2}, s ≠ t →
      |∑ i, w28 s.1 i * w28 t.1 i| = 8 := by
    intro s t hst
    rw [w28_dot _ _ s.2 t.2]
    have h1 : (s.1 ∩ t.1).card ≤ 1 := by
      by_contra h
      have h2 : s.1 ∩ t.1 = s.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [s.2]; omega)
      have h3 : s.1 ⊆ t.1 := h2 ▸ Finset.inter_subset_right
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le h3 (by rw [s.2, t.2])))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h <;> rw [h] <;> norm_num
  refine ⟨by decide, inj, ?_, ?_, ?_⟩
  · intro u
    constructor
    · rintro ⟨⟨s, hs⟩, rfl⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
      exact ⟨i, j, hij, by funext k; simp [w28]⟩
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨⟨{i, j}, Finset.card_pair hij⟩, by funext k; simp [w28]⟩
  · set U := Submodule.span ℝ
      (Set.range fun s : {s : Finset (Fin 8) // s.card = 2} => w28 s.1) with hU
    let φ : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, x i := by
      intro x
      simp [φ]
    have hle : U ≤ LinearMap.ker φ := by
      rw [hU, Submodule.span_le]
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      have h : ∀ i, w28 s i = 4 * (if i ∈ s then 1 else 0) - 1 := by
        intro i
        simp only [w28]
        split_ifs <;> norm_num
      simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ, h, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hs]
      norm_num
    have diff : ∀ a b : Fin 8, a ≠ b → (Pi.single a 1 - Pi.single b 1 : Fin 8 → ℝ) ∈ U := by
      intro a b hab
      have : ∀ a b : Fin 8, ∃ c, c ≠ a ∧ c ≠ b := by decide
      obtain ⟨c, hca, hcb⟩ := this a b
      have h1 : w28 {a, c} ∈ U := Submodule.subset_span ⟨⟨_, Finset.card_pair hca.symm⟩, rfl⟩
      have h2 : w28 {b, c} ∈ U := Submodule.subset_span ⟨⟨_, Finset.card_pair hcb.symm⟩, rfl⟩
      have : (Pi.single a 1 - Pi.single b 1 : Fin 8 → ℝ)
          = (4 : ℝ)⁻¹ • (w28 {a, c} - w28 {b, c}) := by
        funext k
        simp only [Pi.sub_apply, Pi.smul_apply, w28, Finset.mem_insert, Finset.mem_singleton,
          Pi.single_apply, smul_eq_mul]
        by_cases hka : k = a
        · subst hka
          simp [hab, hca.symm]
          norm_num
        by_cases hkb : k = b
        · subst hkb
          simp [hab.symm, hcb.symm]
          norm_num
        by_cases hkc : k = c
        · simp [hkc, hca, hcb]
        · simp [hka, hkb, hkc]
      rw [this]
      exact U.smul_mem _ (U.sub_mem h1 h2)
    have hge : LinearMap.ker φ ≤ U := by
      intro x hx
      rw [LinearMap.mem_ker, hφ] at hx
      have : x = ∑ i, x i • (Pi.single i 1 - Pi.single 7 1 : Fin 8 → ℝ) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx, zero_smul, sub_zero]
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      refine U.sum_mem fun i _ => U.smul_mem _ ?_
      by_cases h : i = 7
      · simp [h]
      · exact diff i 7 h
    have heq : U = LinearMap.ker φ := le_antisymm hle hge
    have hr : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      exact ⟨Pi.single 0 y, by simp [hφ]⟩
    have h := φ.finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    rw [heq]
    omega
  · intro s t hst
    refine ⟨fun c hc => ?_, ?_⟩
    · have h1 : ∑ i, w28 s.1 i * w28 t.1 i = c * 24 := by
        rw [hc, ← selfdot t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_assoc]
      have h2 := other s t hst
      rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)] at h2
      have h3 : ∑ i, w28 s.1 i * w28 s.1 i = c * c * 24 := by
        rw [hc, ← selfdot t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [selfdot s] at h3
      have h4 : |c| * |c| = 1 := by rw [abs_mul_abs_self]; linarith
      nlinarith [abs_nonneg c]
    · rw [other s t hst, selfdot s, selfdot t, Real.mul_self_sqrt (by norm_num)]
      norm_num

end Lines28

section Cubic

open MvPolynomial

/-- The linear polynomial `α x + β y + γ`. -/
noncomputable def lin (α β γ : ℝ) : MvPolynomial (Fin 2) ℝ := C α * X 0 + C β * X 1 + C γ

/-- The value of a polynomial at a point of the plane. -/
noncomputable def at2 (q : ℝ × ℝ) (P : MvPolynomial (Fin 2) ℝ) : ℝ := eval ![q.1, q.2] P

lemma at2_lin (q : ℝ × ℝ) (α β γ : ℝ) : at2 q (lin α β γ) = α * q.1 + β * q.2 + γ := by
  simp [at2, lin]

lemma at2_mul (q : ℝ × ℝ) (P Q : MvPolynomial (Fin 2) ℝ) : at2 q (P * Q) = at2 q P * at2 q Q := by
  simp [at2]

lemma sub_aeval_mem (I : Ideal (MvPolynomial (Fin 2) ℝ)) (f : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (h : ∀ i, X i - f i ∈ I) (P : MvPolynomial (Fin 2) ℝ) : P - aeval f P ∈ I := by
  have : (Ideal.Quotient.mkₐ ℝ I).comp (aeval f) = Ideal.Quotient.mkₐ ℝ I := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.2 (h i)).symm
  have h2 := congrArg (fun φ => φ P) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  exact Ideal.Quotient.eq.1 h2.symm

/-- A polynomial that is zero on the whole line is divisible by the equation of the line. -/
lemma dvd_of_line (α β γ : ℝ) (h : α ≠ 0 ∨ β ≠ 0) (Q : MvPolynomial (Fin 2) ℝ)
    (hQ : ∀ q : ℝ × ℝ, α * q.1 + β * q.2 + γ = 0 → at2 q Q = 0) : lin α β γ ∣ Q := by
  have eval_aeval : ∀ (f : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ),
      eval x (aeval f Q) = eval (fun i => eval x (f i)) Q := by
    intro f x
    have h := comp_aeval_apply f (aeval x : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ) Q
    simpa only [aeval_eq_eval] using h
  have key : ∀ (f : Fin 2 → MvPolynomial (Fin 2) ℝ), (∀ i, lin α β γ ∣ X i - f i) →
      (∀ x : Fin 2 → ℝ, α * eval x (f 0) + β * eval x (f 1) + γ = 0) → lin α β γ ∣ Q := by
    intro f hf hline
    have h1 : aeval f Q = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero, eval_aeval]
      have := hQ (eval x (f 0), eval x (f 1)) (hline x)
      unfold at2 at this
      have e : (fun i => eval x (f i)) = ![eval x (f 0), eval x (f 1)] := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact this
    have := sub_aeval_mem (Ideal.span {lin α β γ}) f
      (fun i => Ideal.mem_span_singleton.2 (hf i)) Q
    rwa [h1, sub_zero, Ideal.mem_span_singleton] at this
  rcases h with hα | hβ
  · refine key ![C (-α⁻¹) * (C β * X 1 + C γ), X 1] (fun i => ?_) (fun x => ?_)
    · fin_cases i
      · refine ⟨C α⁻¹, ?_⟩
        have hc : (C α : MvPolynomial (Fin 2) ℝ) * C α⁻¹ = 1 := by
          rw [← C_mul, mul_inv_cancel₀ hα, C_1]
        simp [lin, C_neg]
        linear_combination (-X 0 : MvPolynomial (Fin 2) ℝ) * hc
      · simp
    · simp
      field_simp
      ring
  · refine key ![X 0, C (-β⁻¹) * (C α * X 0 + C γ)] (fun i => ?_) (fun x => ?_)
    · fin_cases i
      · simp
      · refine ⟨C β⁻¹, ?_⟩
        have hc : (C β : MvPolynomial (Fin 2) ℝ) * C β⁻¹ = 1 := by
          rw [← C_mul, mul_inv_cancel₀ hβ, C_1]
        simp [lin, C_neg]
        linear_combination (-X 1 : MvPolynomial (Fin 2) ℝ) * hc
    · simp
      field_simp
      ring

/-- A polynomial of degree at most `n` with `n + 1` zeros on a line is divisible by it, and the
quotient has degree at most `n - 1`. -/
lemma line_factor (α β γ : ℝ) (h : α ≠ 0 ∨ β ≠ 0) (Q : MvPolynomial (Fin 2) ℝ) (n : ℕ)
    (hn : 1 ≤ n) (hQ : Q.totalDegree ≤ n) (pts : Fin (n + 1) → ℝ × ℝ)
    (hinj : Function.Injective pts) (hon : ∀ k, α * (pts k).1 + β * (pts k).2 + γ = 0)
    (hz : ∀ k, at2 (pts k) Q = 0) :
    ∃ R : MvPolynomial (Fin 2) ℝ, Q = lin α β γ * R ∧ R.totalDegree ≤ n - 1 := by
  have hd : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have h1 : α ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg β]) (sq_nonneg _)
    have h2 : β ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg α]) (sq_nonneg _)
    rcases h with h | h
    · exact h (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · exact h (pow_eq_zero_iff two_ne_zero |>.1 h2)
  set q0 := pts 0 with hq0
  -- the parameter of a point of the line
  let τ : ℝ × ℝ → ℝ := fun q => (-β * (q.1 - q0.1) + α * (q.2 - q0.2)) / (α ^ 2 + β ^ 2)
  have param : ∀ q : ℝ × ℝ, α * q.1 + β * q.2 + γ = 0 →
      q.1 = q0.1 - β * τ q ∧ q.2 = q0.2 + α * τ q := by
    intro q hq
    have h0 := hon 0
    rw [← hq0] at h0
    have e : α * (q.1 - q0.1) + β * (q.2 - q0.2) = 0 := by linear_combination hq - h0
    constructor
    · simp only [τ]
      field_simp
      linear_combination α * e
    · simp only [τ]
      field_simp
      linear_combination β * e
  let g : Fin 2 → Polynomial ℝ :=
    ![Polynomial.C q0.1 - Polynomial.C β * Polynomial.X,
      Polynomial.C q0.2 + Polynomial.C α * Polynomial.X]
  set f : Polynomial ℝ := aeval g Q with hf
  have fev : ∀ t : ℝ, f.eval t = at2 (q0.1 - β * t, q0.2 + α * t) Q := by
    intro t
    have h1 := comp_aeval_apply g (Polynomial.aeval t : Polynomial ℝ →ₐ[ℝ] ℝ) Q
    rw [Polynomial.coe_aeval_eq_eval] at h1
    rw [hf]
    refine h1.trans ?_
    unfold at2
    rw [aeval_eq_eval]
    have e : (fun i => Polynomial.eval t (g i)) = ![q0.1 - β * t, q0.2 + α * t] := by
      funext i
      fin_cases i <;> simp [g]
    exact congrArg (fun x => eval x Q) e
  have fdeg : f.natDegree ≤ n := by
    rw [hf]
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd' => ?_
    have hdeg : d.sum (fun _ e => e) ≤ n := (le_totalDegree hd').trans hQ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    have g0 : (g 0).natDegree ≤ 1 := by
      simp only [g, Matrix.cons_val_zero]
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      exact max_le (by omega) (by simpa using Polynomial.natDegree_C_mul_X_pow_le β 1)
    have g1 : (g 1).natDegree ≤ 1 := by
      simp only [g, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      exact max_le (by omega) (by simpa using Polynomial.natDegree_C_mul_X_pow_le α 1)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h0 := Polynomial.natDegree_pow_le (p := g 0) (n := d 0)
    have h1 := Polynomial.natDegree_pow_le (p := g 1) (n := d 1)
    have h0' := Nat.mul_le_mul_left (d 0) g0
    have h1' := Nat.mul_le_mul_left (d 1) g1
    omega
  have f0 : f = 0 := by
    have tinj : Function.Injective (fun k => τ (pts k)) := by
      intro a b hab
      apply hinj
      have pa := param _ (hon a)
      have pb := param _ (hon b)
      simp only at hab
      refine Prod.ext ?_ ?_
      · rw [pa.1, pb.1, hab]
      · rw [pa.2, pb.2, hab]
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f tinj (fun k => ?_) ?_
    · rw [fev]
      have pk := param _ (hon k)
      rw [← pk.1, ← pk.2]
      exact hz k
    · rw [Fintype.card_fin]
      omega
  obtain ⟨R, hR⟩ := dvd_of_line α β γ h Q (fun q hq => by
    have pq := param q hq
    have := fev (τ q)
    rw [f0, Polynomial.eval_zero, ← pq.1, ← pq.2] at this
    exact this.symm)
  refine ⟨R, hR, ?_⟩
  by_cases hR0 : R = 0
  · simp [hR0]
  have hl : lin α β γ ≠ 0 := by
    intro h0
    have e0 := congrArg (at2 (0, 0)) h0
    have e1 := congrArg (at2 (1, 0)) h0
    have e2 := congrArg (at2 (0, 1)) h0
    simp [at2_lin] at e0 e1 e2
    simp [at2] at e0 e1 e2
    rcases h with h | h
    · apply h
      linarith
    · apply h
      linarith
  have hl1 : 1 ≤ (lin α β γ).totalDegree := by
    by_contra h0
    have h1 : (lin α β γ).totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h1
    have e : ∀ q : ℝ × ℝ, at2 q (lin α β γ) = (lin α β γ).coeff 0 := by
      intro q
      conv_lhs => rw [h1]
      simp [at2]
    have e0 := (e (1, 0)).trans (e (0, 0)).symm
    have e1 := (e (0, 1)).trans (e (0, 0)).symm
    rw [at2_lin, at2_lin] at e0 e1
    simp at e0 e1
    rcases h with h | h
    · exact h e0
    · exact h e1
  have := totalDegree_mul_of_isDomain hl hR0
  rw [← hR] at this
  omega

lemma lin_totalDegree (α β γ : ℝ) : (lin α β γ).totalDegree ≤ 1 := by
  unfold lin
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · rw [totalDegree_C]
    omega

lemma ninth_aux (α β γ α' β' γ' : Fin 3 → ℝ)
    (ha : ∀ i, α i ≠ 0 ∨ β i ≠ 0) (_hb : ∀ j, α' j ≠ 0 ∨ β' j ≠ 0)
    (p : Fin 3 → Fin 3 → ℝ × ℝ)
    (meet : ∀ i j q, (at2 q (lin (α i) (β i) (γ i)) = 0 ∧ at2 q (lin (α' j) (β' j) (γ' j)) = 0) ↔
      q = p i j)
    (dist : Function.Injective fun ij : Fin 3 × Fin 3 => p ij.1 ij.2)
    (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ 3)
    (hz : ∀ i j, (i, j) ≠ (2, 2) → at2 (p i j) P = 0) :
    ∃ c d : ℝ, P = C c * (lin (α' 0) (β' 0) (γ' 0) * lin (α' 1) (β' 1) (γ' 1)
        * lin (α' 2) (β' 2) (γ' 2))
      + C d * (lin (α 0) (β 0) (γ 0) * lin (α 1) (β 1) (γ 1) * lin (α 2) (β 2) (γ 2)) := by
  set a : Fin 3 → MvPolynomial (Fin 2) ℝ := fun i => lin (α i) (β i) (γ i) with hadef
  set b : Fin 3 → MvPolynomial (Fin 2) ℝ := fun j => lin (α' j) (β' j) (γ' j) with hbdef
  set B := b 0 * b 1 * b 2 with hB
  change ∃ c d : ℝ, P = C c * B + C d * (a 0 * a 1 * a 2)
  have ona : ∀ i j, at2 (p i j) (a i) = 0 := fun i j => ((meet i j _).2 rfl).1
  have onb : ∀ i j, at2 (p i j) (b j) = 0 := fun i j => ((meet i j _).2 rfl).2
  have off : ∀ i k j, i ≠ k → at2 (p i j) (a k) ≠ 0 := by
    intro i k j hik h
    have := (meet k j _).1 ⟨h, onb i j⟩
    have := @dist (i, j) (k, j) this
    exact hik (congrArg Prod.fst this)
  have Bz : ∀ i j, at2 (p i j) B = 0 := by
    intro i j
    have := onb i j
    rw [hB, at2_mul, at2_mul]
    fin_cases j <;> simp_all
  have lineEq : ∀ (i : Fin 3) (q : ℝ × ℝ), at2 q (a i) = 0 ↔ α i * q.1 + β i * q.2 + γ i = 0 := by
    intro i q
    rw [hadef]
    exact Iff.of_eq (congrArg (· = 0) (at2_lin q _ _ _))
  -- a fourth point on the first line
  have : ∃ q : ℝ × ℝ, at2 q (a 0) = 0 ∧ ∀ j, q ≠ p 0 j := by
    have hinf : {q : ℝ × ℝ | at2 q (a 0) = 0}.Infinite := by
      have h0 := (lineEq 0 (p 0 0)).1 (ona 0 0)
      have : Function.Injective fun t : ℝ =>
          (((p 0 0).1 - β 0 * t, (p 0 0).2 + α 0 * t) : ℝ × ℝ) := by
        intro s t h
        simp only [Prod.mk.injEq] at h
        rcases ha 0 with h' | h'
        · exact mul_left_cancel₀ h' (by linarith [h.2])
        · exact mul_left_cancel₀ h' (by linarith [h.1])
      refine Set.infinite_of_injective_forall_mem this fun t => ?_
      rw [Set.mem_setOf_eq, lineEq]
      linear_combination h0
    obtain ⟨q, hq, hn⟩ := hinf.exists_notMem_finset (Finset.univ.image (p 0))
    exact ⟨q, hq, fun j h => hn (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h.symm⟩)⟩
  obtain ⟨q, hq0, hqne⟩ := this
  have hbq : ∀ j, at2 q (b j) ≠ 0 := fun j h => hqne j ((meet 0 j q).1 ⟨hq0, h⟩)
  have hBq : at2 q B ≠ 0 := by
    rw [hB, at2_mul, at2_mul]
    exact mul_ne_zero (mul_ne_zero (hbq 0) (hbq 1)) (hbq 2)
  set c := at2 q P / at2 q B with hc
  have hBdeg : B.totalDegree ≤ 3 := by
    rw [hB]
    refine (totalDegree_mul _ _).trans ?_
    have := (totalDegree_mul (b 0) (b 1)).trans
      (Nat.add_le_add (lin_totalDegree _ _ _) (lin_totalDegree _ _ _))
    have h2 : (b 2).totalDegree ≤ 1 := lin_totalDegree _ _ _
    omega
  set Q0 := P - C c * B with hQ0
  have hQ0deg : Q0.totalDegree ≤ 3 := by
    refine (totalDegree_sub _ _).trans (max_le hP ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    omega
  have atQ0 : ∀ x, at2 x Q0 = at2 x P - c * at2 x B := by
    intro x
    simp [hQ0, at2]
  have row0 : ∀ j : Fin 3, at2 (p 0 j) Q0 = 0 := by
    intro j
    rw [atQ0, Bz, hz 0 j (by simp)]
    ring
  have q0 : at2 q Q0 = 0 := by
    rw [atQ0, hc, div_mul_cancel₀ _ hBq, sub_self]
  have pinj : ∀ i, Function.Injective (p i) := by
    intro i x y h
    exact congrArg Prod.snd (@dist (i, x) (i, y) h)
  have four : Function.Injective (Fin.cons q (p 0) : Fin (3 + 1) → ℝ × ℝ) := by
    rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨j, hj⟩ => hqne j hj.symm, pinj 0⟩
  obtain ⟨R1, hR1, hR1d⟩ := line_factor (α 0) (β 0) (γ 0) (ha 0) Q0 3 (by norm_num) hQ0deg
    (Fin.cons q (p 0)) four
    (by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact (lineEq 0 q).1 hq0
      · rw [Fin.cons_succ]
        exact (lineEq 0 _).1 (ona 0 j))
    (by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact q0
      · rw [Fin.cons_succ]
        exact row0 j)
  change Q0 = a 0 * R1 at hR1
  have z1 : ∀ j : Fin 3, at2 (p 1 j) R1 = 0 := by
    intro j
    have h := atQ0 (p 1 j)
    rw [Bz, hz 1 j (by simp), hR1, at2_mul] at h
    simp at h
    exact h.resolve_left (off 1 0 j (by decide))
  obtain ⟨R2, hR2, hR2d⟩ := line_factor (α 1) (β 1) (γ 1) (ha 1) R1 2 (by norm_num) hR1d
    (p 1) (pinj 1) (fun j => (lineEq 1 _).1 (ona 1 j)) z1
  change R1 = a 1 * R2 at hR2
  have z2 : ∀ j : Fin 2, at2 (p 2 j.castSucc) R2 = 0 := by
    intro j
    have h := atQ0 (p 2 j.castSucc)
    have hj : ((2 : Fin 3), j.castSucc) ≠ (2, 2) := by
      intro h
      have := congrArg Prod.snd h
      exact absurd this (Fin.castSucc_lt_last j).ne
    rw [Bz, hz 2 _ hj, hR1, hR2, at2_mul, at2_mul] at h
    simp at h
    rcases h with h | h | h
    · exact absurd h (off 2 0 _ (by decide))
    · exact absurd h (off 2 1 _ (by decide))
    · exact h
  obtain ⟨R3, hR3, hR3d⟩ := line_factor (α 2) (β 2) (γ 2) (ha 2) R2 1 (by norm_num) hR2d
    (fun j : Fin 2 => p 2 j.castSucc) ((pinj 2).comp (Fin.castSucc_injective _))
    (fun j => (lineEq 2 _).1 (ona 2 _)) z2
  change R2 = a 2 * R3 at hR3
  have hR3c : R3 = C (R3.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (by omega)
  refine ⟨c, R3.coeff 0, ?_⟩
  have : P = C c * B + Q0 := by rw [hQ0]; ring
  rw [this, hR1, hR2, hR3, ← hR3c]
  ring

/-- `ninth-point` -/
theorem ninth_point (α β γ α' β' γ' : Fin 3 → ℝ)
    (ha : ∀ i, α i ≠ 0 ∨ β i ≠ 0) (hb : ∀ j, α' j ≠ 0 ∨ β' j ≠ 0)
    (p : Fin 3 → Fin 3 → ℝ × ℝ)
    (meet : ∀ i j q, (at2 q (lin (α i) (β i) (γ i)) = 0 ∧ at2 q (lin (α' j) (β' j) (γ' j)) = 0) ↔
      q = p i j)
    (dist : Function.Injective fun ij : Fin 3 × Fin 3 => p ij.1 ij.2)
    (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ 3) (i0 j0 : Fin 3)
    (hz : ∀ i j, (i, j) ≠ (i0, j0) → at2 (p i j) P = 0) :
    at2 (p i0 j0) P = 0 ∧ ∃ c d : ℝ,
      P = C c * (lin (α' 0) (β' 0) (γ' 0) * lin (α' 1) (β' 1) (γ' 1)
          * lin (α' 2) (β' 2) (γ' 2))
        + C d * (lin (α 0) (β 0) (γ 0) * lin (α 1) (β 1) (γ 1) * lin (α 2) (β 2) (γ 2)) := by
  set σ := Equiv.swap i0 2 with hσ
  set τ := Equiv.swap j0 2 with hτ
  have perm : ∀ (f : Fin 3 → MvPolynomial (Fin 2) ℝ) (e : Equiv.Perm (Fin 3)),
      f (e 0) * f (e 1) * f (e 2) = f 0 * f 1 * f 2 := by
    intro f e
    have := Equiv.prod_comp e f
    simpa only [Fin.prod_univ_three] using this
  obtain ⟨c, d, h⟩ := ninth_aux (α ∘ σ) (β ∘ σ) (γ ∘ σ) (α' ∘ τ) (β' ∘ τ) (γ' ∘ τ)
    (fun i => ha _) (fun j => hb _) (fun i j => p (σ i) (τ j)) (fun i j q => meet _ _ q)
    (by
      intro x y h
      have := @dist (σ x.1, τ x.2) (σ y.1, τ y.2) h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
      exact Prod.ext this.1 this.2)
    P hP
    (by
      intro i j hij
      apply hz
      intro h
      apply hij
      simp only [Prod.mk.injEq] at h ⊢
      refine ⟨σ.injective ?_, τ.injective ?_⟩
      · rw [h.1, hσ, Equiv.swap_apply_right]
      · rw [h.2, hτ, Equiv.swap_apply_right])
  simp only [Function.comp_apply] at h
  rw [perm (fun j => lin (α' j) (β' j) (γ' j)) τ, perm (fun i => lin (α i) (β i) (γ i)) σ] at h
  refine ⟨?_, c, d, h⟩
  have h1 : at2 (p i0 j0) (lin (α' j0) (β' j0) (γ' j0)) = 0 := ((meet i0 j0 _).2 rfl).2
  have h2 : at2 (p i0 j0) (lin (α i0) (β i0) (γ i0)) = 0 := ((meet i0 j0 _).2 rfl).1
  have z : ∀ (f : Fin 3 → MvPolynomial (Fin 2) ℝ) (k : Fin 3), at2 (p i0 j0) (f k) = 0 →
      at2 (p i0 j0) (f 0 * f 1 * f 2) = 0 := by
    intro f k hk
    rw [at2_mul, at2_mul]
    fin_cases k <;> simp_all
  have hb0 := z (fun j => lin (α' j) (β' j) (γ' j)) j0 h1
  have ha0 := z (fun i => lin (α i) (β i) (γ i)) i0 h2
  have key : ∀ (q : ℝ × ℝ) (A B : MvPolynomial (Fin 2) ℝ), at2 q A = 0 → at2 q B = 0 →
      at2 q (C c * A + C d * B) = 0 := by
    intro q A B hA hB
    unfold at2 at hA hB ⊢
    simp [hA, hB]
  have := key _ _ _ hb0 ha0
  rwa [← h] at this

end Cubic

section Pascal

/-- `X` lies on the line through `A` and `B`. -/
def OnLine (A B X : ℝ × ℝ) : Prop :=
  (B.1 - A.1) * (X.2 - A.2) - (B.2 - A.2) * (X.1 - A.1) = 0

/-- The cross product of the directions of `AB` and `CD`; zero exactly if they are parallel. -/
def cr (A B C D : ℝ × ℝ) : ℝ := (B.1 - A.1) * (D.2 - C.2) - (B.2 - A.2) * (D.1 - C.1)

/-- `hexagon-on-an-ellipse` -/
theorem hexagon_on_an_ellipse (a b c d e f : ℝ) (hdisc : b ^ 2 - 4 * a * c < 0)
    (P : Fin 6 → ℝ × ℝ) (hP : Function.Injective P)
    (hon : ∀ i, a * (P i).1 ^ 2 + b * (P i).1 * (P i).2 + c * (P i).2 ^ 2
      + d * (P i).1 + e * (P i).2 + f = 0)
    (h1 : cr (P 0) (P 1) (P 3) (P 4) ≠ 0) (h2 : cr (P 1) (P 2) (P 4) (P 5) ≠ 0)
    (h3 : cr (P 2) (P 3) (P 5) (P 0) ≠ 0) :
    (∃ X Y Z : ℝ × ℝ, (OnLine (P 0) (P 1) X ∧ OnLine (P 3) (P 4) X) ∧
      (OnLine (P 1) (P 2) Y ∧ OnLine (P 4) (P 5) Y) ∧
      (OnLine (P 2) (P 3) Z ∧ OnLine (P 5) (P 0) Z)) ∧
    ∀ X Y Z : ℝ × ℝ, OnLine (P 0) (P 1) X → OnLine (P 3) (P 4) X →
      OnLine (P 1) (P 2) Y → OnLine (P 4) (P 5) Y →
      OnLine (P 2) (P 3) Z → OnLine (P 5) (P 0) Z → Collinear ℝ ({X, Y, Z} : Set (ℝ × ℝ)) := by
  have meetex : ∀ A B C D : ℝ × ℝ, cr A B C D ≠ 0 → ∃ X, OnLine A B X ∧ OnLine C D X := by
    intro A B C D h
    set t := ((C.1 - A.1) * (D.2 - C.2) - (C.2 - A.2) * (D.1 - C.1)) / cr A B C D with ht
    have ht' : t * cr A B C D = (C.1 - A.1) * (D.2 - C.2) - (C.2 - A.2) * (D.1 - C.1) :=
      div_mul_cancel₀ _ h
    refine ⟨(A.1 + t * (B.1 - A.1), A.2 + t * (B.2 - A.2)), ?_, ?_⟩
    · unfold OnLine
      ring
    · unfold OnLine
      simp only
      unfold cr at ht'
      linear_combination -ht'
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX⟩ := meetex _ _ _ _ h1
    obtain ⟨Y, hY⟩ := meetex _ _ _ _ h2
    obtain ⟨Z, hZ⟩ := meetex _ _ _ _ h3
    exact ⟨X, Y, Z, hX, hY, hZ⟩
  intro X Y Z hX1 hX2 hY1 hY2 hZ1 hZ2
  set E : ℝ × ℝ → ℝ := fun q => a * q.1 ^ 2 + b * q.1 * q.2 + c * q.2 ^ 2
    + d * q.1 + e * q.2 + f with hE
  have definite : ∀ x y : ℝ, a * x ^ 2 + b * x * y + c * y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    have ha : a ≠ 0 := by
      intro h0
      rw [h0] at hdisc
      nlinarith [sq_nonneg b]
    have key : (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 = 0 := by
      linear_combination (4 * a) * h
    have hy2 : y ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * a * x + b * y), sq_nonneg y]
    have hy : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 hy2
    refine ⟨?_, hy⟩
    rw [hy] at h
    have : a * x ^ 2 = 0 := by linear_combination h
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left ha)
  -- a point of the line `AB` has a parameter
  have param : ∀ A B Q : ℝ × ℝ, A ≠ B → OnLine A B Q →
      ∃ t : ℝ, Q.1 = A.1 + t * (B.1 - A.1) ∧ Q.2 = A.2 + t * (B.2 - A.2) := by
    intro A B Q hAB h
    unfold OnLine at h
    by_cases hx : B.1 - A.1 = 0
    · have hy : B.2 - A.2 ≠ 0 := by
        intro hy
        exact hAB (Prod.ext (by linarith) (by linarith))
      refine ⟨(Q.2 - A.2) / (B.2 - A.2), ?_, by field_simp; ring⟩
      rw [hx] at h ⊢
      have : (B.2 - A.2) * (Q.1 - A.1) = 0 := by linear_combination -h
      have := (mul_eq_zero.1 this).resolve_left hy
      linarith
    · refine ⟨(Q.1 - A.1) / (B.1 - A.1), by field_simp; ring, ?_⟩
      field_simp
      linear_combination h
  -- a line has at most two points on the ellipse
  have two : ∀ A B Q : ℝ × ℝ, A ≠ B → E A = 0 → E B = 0 → E Q = 0 → OnLine A B Q →
      Q = A ∨ Q = B := by
    intro A B Q hAB hA hB hQ h
    obtain ⟨t, t1, t2⟩ := param A B Q hAB h
    set x := B.1 - A.1 with hx
    set y := B.2 - A.2 with hy
    set q := a * x ^ 2 + b * x * y + c * y ^ 2 with hq
    have hq0 : q ≠ 0 := by
      intro h0
      obtain ⟨u, w⟩ := definite x y h0
      exact hAB (Prod.ext (by linarith) (by linarith))
    have expand : ∀ s : ℝ, a * (A.1 + s * x) ^ 2 + b * (A.1 + s * x) * (A.2 + s * y)
        + c * (A.2 + s * y) ^ 2 + d * (A.1 + s * x) + e * (A.2 + s * y) + f
        = q * s * (s - 1) + (1 - s) * E A + s * E B := by
      intro s
      have b1 : B.1 = A.1 + x := by rw [hx]; ring
      have b2 : B.2 = A.2 + y := by rw [hy]; ring
      simp only [hE, hq, b1, b2]
      ring
    have h0 : q * t * (t - 1) = 0 := by
      have := expand t
      rw [← t1, ← t2, hA, hB] at this
      have hQ' : a * Q.1 ^ 2 + b * Q.1 * Q.2 + c * Q.2 ^ 2 + d * Q.1 + e * Q.2 + f = 0 := hQ
      rw [hQ'] at this
      linear_combination -this
    rcases mul_eq_zero.1 h0 with h0 | h0
    · have ht : t = 0 := (mul_eq_zero.1 h0).resolve_left hq0
      left
      refine Prod.ext ?_ ?_
      · rw [t1, ht]; ring
      · rw [t2, ht]; ring
    · have ht : t = 1 := by linarith
      right
      refine Prod.ext ?_ ?_
      · rw [t1, ht, hx]; ring
      · rw [t2, ht, hy]; ring
  have ne : ∀ i j : Fin 6, i ≠ j → P i ≠ P j := fun i j h h' => h (hP h')
  have no3 : ∀ i j k : Fin 6, i ≠ j → k ≠ i → k ≠ j → ¬ OnLine (P i) (P j) (P k) := by
    intro i j k hij hki hkj h
    rcases two _ _ _ (ne i j hij) (hon i) (hon j) (hon k) h with h | h
    · exact hki (hP h)
    · exact hkj (hP h)
  -- two lines of the hexagon which have a vertex in common are not parallel
  have adj : ∀ A B C : ℝ × ℝ, B ≠ C → ∀ Q : ℝ × ℝ, OnLine A B Q → OnLine B C Q → Q ≠ B →
      A ≠ B → OnLine A B C := by
    intro A B C hBC Q hq1 hq2 hQB hAB
    obtain ⟨s, s1, s2⟩ := param A B Q hAB hq1
    obtain ⟨t, t1, t2⟩ := param B C Q hBC hq2
    have hs : s - 1 ≠ 0 := by
      intro h
      apply hQB
      have : s = 1 := by linarith
      exact Prod.ext (by rw [s1, this]; ring) (by rw [s2, this]; ring)
    unfold OnLine
    have ht : t ≠ 0 := by
      intro h
      apply hQB
      exact Prod.ext (by rw [t1, h]; ring) (by rw [t2, h]; ring)
    have e1 : (s - 1) * (B.1 - A.1) = t * (C.1 - B.1) := by linear_combination t1 - s1
    have e2 : (s - 1) * (B.2 - A.2) = t * (C.2 - B.2) := by linear_combination t2 - s2
    have : t * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
      linear_combination -(B.1 - A.1) * e2 + (B.2 - A.2) * e1
    exact (mul_eq_zero.1 this).resolve_left ht
  have swapL : ∀ A B Q : ℝ × ℝ, OnLine A B Q → OnLine B A Q := by
    intro A B Q h
    unfold OnLine at h ⊢
    linear_combination -h
  -- the three meeting points are not on the ellipse
  have off : ∀ i j k l : Fin 6, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∀ Q, OnLine (P i) (P j) Q → OnLine (P k) (P l) Q → E Q ≠ 0 := by
    intro i j k l hij hkl hik hil hjk hjl Q q1 q2 h
    rcases two _ _ _ (ne i j hij) (hon i) (hon j) h q1 with rfl | rfl
    · exact no3 k l i hkl hik hil q2
    · exact no3 k l j hkl hjk hjl q2
  have eX : E X ≠ 0 := off 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) X hX1 hX2
  have eY : E Y ≠ 0 := off 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) Y hY1 hY2
  have eZ : E Z ≠ 0 := off 2 3 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) Z hZ1 hZ2
  have nv : ∀ Q, E Q ≠ 0 → ∀ i, Q ≠ P i := by
    intro Q h i h'
    exact h (h' ▸ hon i)
  have XY : X ≠ Y := by
    intro h
    subst h
    have := adj (P 0) (P 1) (P 2) (ne _ _ (by decide)) X hX1 hY1 (nv X eX 1) (ne _ _ (by decide))
    exact no3 0 1 2 (by decide) (by decide) (by decide) this
  have XZ : X ≠ Z := by
    intro h
    subst h
    have := adj (P 5) (P 0) (P 1) (ne _ _ (by decide)) X hZ2 hX1 (nv X eX 0) (ne _ _ (by decide))
    exact no3 5 0 1 (by decide) (by decide) (by decide) this
  have YZ : Y ≠ Z := by
    intro h
    subst h
    have := adj (P 1) (P 2) (P 3) (ne _ _ (by decide)) Y hY1 hZ1 (nv Y eY 2) (ne _ _ (by decide))
    exact no3 1 2 3 (by decide) (by decide) (by decide) this
  -- the two triples of sides as equations
  set α : ℝ × ℝ → ℝ × ℝ → ℝ := fun A B => -(B.2 - A.2) with hα
  set β : ℝ × ℝ → ℝ × ℝ → ℝ := fun A B => B.1 - A.1 with hβ
  set γ : ℝ × ℝ → ℝ × ℝ → ℝ := fun A B => (B.2 - A.2) * A.1 - (B.1 - A.1) * A.2 with hγ
  have val : ∀ A B Q, at2 Q (lin (α A B) (β A B) (γ A B)) = 0 ↔ OnLine A B Q := by
    intro A B Q
    rw [at2_lin]
    unfold OnLine
    simp only [hα, hβ, hγ]
    constructor <;> intro h <;> linear_combination h
  have nz : ∀ A B : ℝ × ℝ, A ≠ B → α A B ≠ 0 ∨ β A B ≠ 0 := by
    intro A B h
    by_contra h'
    push Not at h'
    simp only [hα, hβ, neg_eq_zero] at h'
    exact h (Prod.ext (by linarith [h'.2]) (by linarith [h'.1]))
  have uniq : ∀ A B C D : ℝ × ℝ, cr A B C D ≠ 0 → ∀ Q R, OnLine A B Q → OnLine C D Q →
      OnLine A B R → OnLine C D R → Q = R := by
    intro A B C D h Q R q1 q2 r1 r2
    unfold OnLine at q1 q2 r1 r2
    have h1 : cr A B C D * (Q.1 - R.1) = 0 := by
      unfold cr
      linear_combination (D.1 - C.1) * (q1 - r1) - (B.1 - A.1) * (q2 - r2)
    have h2 : cr A B C D * (Q.2 - R.2) = 0 := by
      unfold cr
      linear_combination (D.2 - C.2) * (q1 - r1) - (B.2 - A.2) * (q2 - r2)
    have h1 := (mul_eq_zero.1 h1).resolve_left h
    have h2 := (mul_eq_zero.1 h2).resolve_left h
    exact Prod.ext (by linarith) (by linarith)
  -- non-parallel sides which share a vertex
  have share : ∀ A B C : ℝ × ℝ, ¬ OnLine A B C → cr A B B C ≠ 0 := by
    intro A B C h h'
    apply h
    unfold cr at h'
    unfold OnLine
    linear_combination h'
  set sa : Fin 3 → ℝ × ℝ := ![P 0, P 2, P 4] with hsa
  set ea : Fin 3 → ℝ × ℝ := ![P 1, P 3, P 5] with hea
  set sb : Fin 3 → ℝ × ℝ := ![P 3, P 5, P 1] with hsb
  set eb : Fin 3 → ℝ × ℝ := ![P 4, P 0, P 2] with heb
  set p : Fin 3 → Fin 3 → ℝ × ℝ :=
    ![![X, P 0, P 1], ![P 3, Z, P 2], ![P 4, P 5, Y]] with hp
  have self1 : ∀ A B : ℝ × ℝ, OnLine A B A := by
    intro A B; unfold OnLine; ring
  have self2 : ∀ A B : ℝ × ℝ, OnLine A B B := by
    intro A B; unfold OnLine; ring
  have inc : ∀ i j, OnLine (sa i) (ea i) (p i j) ∧ OnLine (sb j) (eb j) (p i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [hsa, hea, hsb, heb, hp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    exacts [⟨hX1, hX2⟩, ⟨self1 _ _, self2 _ _⟩, ⟨self2 _ _, self1 _ _⟩,
      ⟨self2 _ _, self1 _ _⟩, ⟨hZ1, hZ2⟩, ⟨self1 _ _, self2 _ _⟩,
      ⟨self1 _ _, self2 _ _⟩, ⟨self2 _ _, self1 _ _⟩, ⟨hY2, hY1⟩]
  have notpar : ∀ i j, cr (sa i) (ea i) (sb j) (eb j) ≠ 0 := by
    have flip : ∀ A B C D : ℝ × ℝ, cr C D A B ≠ 0 → cr A B C D ≠ 0 := by
      intro A B C D h h'
      apply h
      unfold cr at h' ⊢
      linear_combination -h'
    have c01 : cr (P 0) (P 1) (P 5) (P 0) ≠ 0 :=
      flip _ _ _ _ (share _ _ _ (no3 5 0 1 (by decide) (by decide) (by decide)))
    have c02 : cr (P 0) (P 1) (P 1) (P 2) ≠ 0 :=
      share _ _ _ (no3 0 1 2 (by decide) (by decide) (by decide))
    have c10 : cr (P 2) (P 3) (P 3) (P 4) ≠ 0 :=
      share _ _ _ (no3 2 3 4 (by decide) (by decide) (by decide))
    have c12 : cr (P 2) (P 3) (P 1) (P 2) ≠ 0 :=
      flip _ _ _ _ (share _ _ _ (no3 1 2 3 (by decide) (by decide) (by decide)))
    have c20 : cr (P 4) (P 5) (P 3) (P 4) ≠ 0 :=
      flip _ _ _ _ (share _ _ _ (no3 3 4 5 (by decide) (by decide) (by decide)))
    have c21 : cr (P 4) (P 5) (P 5) (P 0) ≠ 0 :=
      share _ _ _ (no3 4 5 0 (by decide) (by decide) (by decide))
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [hsa, hea, hsb, heb, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    exacts [h1, c01, c02, c10, h3, c12, c20, c21, flip _ _ _ _ h2]
  have nea : ∀ i, sa i ≠ ea i := by
    intro i
    fin_cases i <;> exact ne _ _ (by decide)
  have neb : ∀ j, sb j ≠ eb j := by
    intro j
    fin_cases j <;> exact ne _ _ (by decide)
  have meet : ∀ i j Q, (at2 Q (lin (α (sa i) (ea i)) (β (sa i) (ea i)) (γ (sa i) (ea i))) = 0 ∧
      at2 Q (lin (α (sb j) (eb j)) (β (sb j) (eb j)) (γ (sb j) (eb j))) = 0) ↔ Q = p i j := by
    intro i j Q
    rw [val, val]
    constructor
    · rintro ⟨q1, q2⟩
      exact uniq _ _ _ _ (notpar i j) _ _ q1 q2 (inc i j).1 (inc i j).2
    · rintro rfl
      exact inc i j
  have dist : Function.Injective fun ij : Fin 3 × Fin 3 => p ij.1 ij.2 := by
    have v : ∀ Q, E Q ≠ 0 → ∀ i, P i ≠ Q := fun Q h i => (nv Q h i).symm
    have key : List.Nodup [X, P 0, P 1, P 3, Z, P 2, P 4, P 5, Y] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨nv X eX _, nv X eX _, nv X eX _, XZ, nv X eX _, nv X eX _, nv X eX _, XY⟩,
        ⟨ne _ _ (by decide), ne _ _ (by decide), v Z eZ _, ne _ _ (by decide),
          ne _ _ (by decide), ne _ _ (by decide), v Y eY _⟩,
        ⟨ne _ _ (by decide), v Z eZ _, ne _ _ (by decide), ne _ _ (by decide),
          ne _ _ (by decide), v Y eY _⟩,
        ⟨v Z eZ _, ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), v Y eY _⟩,
        ⟨nv Z eZ _, nv Z eZ _, nv Z eZ _, YZ.symm⟩,
        ⟨ne _ _ (by decide), ne _ _ (by decide), v Y eY _⟩,
        ⟨ne _ _ (by decide), v Y eY _⟩, v Y eY _⟩
    intro x y h
    have hg : ∀ z : Fin 3 × Fin 3, p z.1 z.2
        = [X, P 0, P 1, P 3, Z, P 2, P 4, P 5, Y].get
          ⟨3 * z.1.1 + z.2.1, by simp only [List.length_cons, List.length_nil]; omega⟩ := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> rfl
    simp only at h
    rw [hg x, hg y] at h
    have := congrArg Fin.val (List.nodup_iff_injective_get.1 key h)
    simp only at this
    have := x.2.2
    have := y.2.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  -- the cubic: the ellipse times the line `XZ`
  set Ep : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a * MvPolynomial.X 0 ^ 2
      + MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1
      + MvPolynomial.C c * MvPolynomial.X 1 ^ 2 + lin d e f with hEp
  have Eval : ∀ Q, at2 Q Ep = E Q := by
    intro Q
    simp [at2, hEp, lin, hE]
    ring
  have Edeg : Ep.totalDegree ≤ 2 := by
    have mono : ∀ (r : ℝ) (i j : Fin 2), (MvPolynomial.C r * MvPolynomial.X i
        * MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      intro r i j
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have := MvPolynomial.totalDegree_mul (MvPolynomial.C r : MvPolynomial (Fin 2) ℝ)
        (MvPolynomial.X i)
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at this
      rw [MvPolynomial.totalDegree_X]
      omega
    have sq : ∀ (r : ℝ) (i : Fin 2), (MvPolynomial.C r * MvPolynomial.X i ^ 2 :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := by
      intro r i
      rw [pow_two, ← mul_assoc]
      exact mono r i i
    rw [hEp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_
      ((lin_totalDegree _ _ _).trans (by norm_num)))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (sq _ _))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (sq _ _) (mono _ _ _))
  set ℓ := lin (α X Z) (β X Z) (γ X Z) with hℓ
  have hdeg : (Ep * ℓ).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have : ℓ.totalDegree ≤ 1 := lin_totalDegree _ _ _
    omega
  have zeros : ∀ i j : Fin 3, (i, j) ≠ (2, 2) → at2 (p i j) (Ep * ℓ) = 0 := by
    intro i j hij
    rw [at2_mul]
    have onE : ∀ k, at2 (P k) Ep = 0 := fun k => (Eval _).trans (hon k)
    have lX : at2 X ℓ = 0 := (val _ _ _).2 (self1 _ _)
    have lZ : at2 Z ℓ = 0 := (val _ _ _).2 (self2 _ _)
    fin_cases i <;> fin_cases j <;>
      simp only [hp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, onE, lX, lZ, zero_mul, mul_zero]
    exact absurd rfl hij
  have res := (ninth_point (fun i => α (sa i) (ea i)) (fun i => β (sa i) (ea i))
    (fun i => γ (sa i) (ea i)) (fun j => α (sb j) (eb j)) (fun j => β (sb j) (eb j))
    (fun j => γ (sb j) (eb j)) (fun i => nz _ _ (nea i)) (fun j => nz _ _ (neb j)) p meet dist
    (Ep * ℓ) hdeg 2 2 zeros).1
  have pY : p 2 2 = Y := rfl
  rw [pY, at2_mul, Eval] at res
  have hY : OnLine X Z Y := (val _ _ _).1 ((mul_eq_zero.1 res).resolve_left eY)
  obtain ⟨t, t1, t2⟩ := param X Z Y XZ hY
  rw [collinear_iff_of_mem (Set.mem_insert X _)]
  refine ⟨Z - X, fun q hq => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with h | h | h
  · exact ⟨0, by rw [h]; simp⟩
  · refine ⟨t, ?_⟩
    rw [h]
    refine Prod.ext ?_ ?_
    · simp [t1, add_comm]
    · simp [t2, add_comm]
  · exact ⟨1, by rw [h]; simp⟩

end Pascal

section Powers

open Polynomial

/-- `sums-of-powers` -/
theorem sums_of_powers (k : ℕ) :
    (∃! S : ℝ[X], S.natDegree ≤ k + 1 ∧ S.eval 0 = 0 ∧ S.comp (X + 1) - S = (X + 1) ^ k) ∧
    ∀ S : ℝ[X], S.natDegree ≤ k + 1 → S.eval 0 = 0 → S.comp (X + 1) - S = (X + 1) ^ k →
      ∀ n : ℕ, 1 ≤ n → S.eval (n : ℝ) = ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k := by
  have vals : ∀ S : ℝ[X], S.eval 0 = 0 → S.comp (X + 1) - S = (X + 1) ^ k →
      ∀ n : ℕ, S.eval (n : ℝ) = ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k := by
    intro S h0 hd n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := congrArg (Polynomial.eval (n : ℝ)) hd
      simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_pow] at this
      rw [Finset.sum_Icc_succ_top (by omega), ← ih]
      push_cast
      linear_combination this
  refine ⟨?_, fun S _ h0 hd n _ => vals S h0 hd n⟩
  set Bp : ℝ[X] := (Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ) with hB
  have hBdeg : Bp.natDegree ≤ k + 1 := by
    refine natDegree_map_le.trans ?_
    rw [Polynomial.bernoulli]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_monomial_le _).trans (by omega)
  have hBd : ∀ x : ℝ, Bp.eval (1 + x) = Bp.eval x + (k + 1) * x ^ k := by
    have : (Polynomial.bernoulli (k + 1)).comp (1 + X)
        = Polynomial.bernoulli (k + 1) + C ((k : ℚ) + 1) * X ^ k := by
      apply Polynomial.funext
      intro x
      rw [eval_comp, eval_add, eval_add, eval_one, eval_X, Polynomial.bernoulli_eval_one_add]
      simp
    intro x
    have h := congrArg (fun q => (q.map (algebraMap ℚ ℝ)).eval x) this
    simpa [map_comp, eval_comp, hB] using h
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  set S : ℝ[X] := C ((k : ℝ) + 1)⁻¹ * (Bp.comp (X + 1) - C (Bp.eval 1)) with hS
  have hSeval : ∀ x : ℝ, S.eval x = ((k : ℝ) + 1)⁻¹ * (Bp.eval (x + 1) - Bp.eval 1) := by
    intro x
    simp [hS, eval_comp]
  have hSdeg : S.natDegree ≤ k + 1 := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ (by simp)))
    refine natDegree_comp_le.trans ?_
    have : (X + 1 : ℝ[X]).natDegree = 1 := by
      rw [← C_1, natDegree_X_add_C]
    rw [this, mul_one]
    exact hBdeg
  have hS0 : S.eval 0 = 0 := by
    rw [hSeval, zero_add, sub_self, mul_zero]
  have hSd : S.comp (X + 1) - S = (X + 1) ^ k := by
    apply Polynomial.funext
    intro x
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_pow, hSeval]
    have := hBd (x + 1)
    rw [add_comm 1] at this
    rw [this]
    field_simp
    ring
  refine ⟨S, ⟨hSdeg, hS0, hSd⟩, ?_⟩
  rintro T ⟨_, hT0, hTd⟩
  refine eq_of_infinite_eval_eq T S ?_
  refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℝ)) ?_
    (Set.infinite_range_of_injective Nat.cast_injective)
  rintro _ ⟨n, rfl⟩
  exact (vals T hT0 hTd n).trans (vals S hS0 hSd n).symm

end Powers

end Arche.Lessons.Claims.P3082B04
