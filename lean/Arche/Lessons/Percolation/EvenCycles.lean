import Mathlib

/-! Auxiliary for `Contours`: a finite set of edges with even degrees is a disjoint union of the
edge sets of cycles. -/

noncomputable section
open SimpleGraph
open scoped Classical
namespace Arche.Lessons.Percolation.EvenCycles

variable {V : Type*} {G : SimpleGraph V}

/-- `S` is the set of the edges of a cycle of `G`. -/
def IsCycleSet (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  ∃ (c : V) (w : G.Walk c c), w.IsCycle ∧ ∀ e, e ∈ S ↔ e ∈ w.edges

/-- All degrees in `F` are even. -/
def EvenDegrees (F : Finset (Sym2 V)) : Prop := ∀ c, Even (F.filter (c ∈ ·)).card

lemma IsCycleSet.even {S : Finset (Sym2 V)} (h : IsCycleSet G S) : EvenDegrees S := by
  obtain ⟨u, w, hw, hS⟩ := h
  obtain rfl : S = w.edges.toFinset := by ext e; rw [hS, List.mem_toFinset]
  intro c
  have := (hw.isTrail.even_countP_edges_iff c).mpr fun h => absurd rfl h
  rw [List.countP_eq_length_filter] at this
  have e : w.edges.toFinset.filter (c ∈ ·) = (w.edges.filter fun e => c ∈ e).toFinset := by
    ext e; simp
  rw [e, List.toFinset_card_of_nodup (hw.isTrail.edges_nodup.filter _)]
  exact this

lemma IsCycleSet.nonempty {S : Finset (Sym2 V)} (h : IsCycleSet G S) : S.Nonempty := by
  obtain ⟨u, w, hw, hS⟩ := h
  by_contra n
  rw [Finset.not_nonempty_iff_eq_empty] at n
  have e : w.edges = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
    simpa [n] using (hS e).mpr he
  have := hw.three_le_length
  rw [← Walk.length_edges, e] at this
  simp at this

/-- A finite set of edges with even degrees that is not empty contains a cycle: otherwise a longest
path would begin with a vertex of degree `1`. -/
lemma exists_cycle {F : Finset (Sym2 V)} (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) (hE : EvenDegrees F)
    (hn : F.Nonempty) : ∃ S ⊆ F, IsCycleSet G S := by
  set K : SimpleGraph V := fromEdgeSet F
  have adj : ∀ {u v}, K.Adj u v ↔ s(u, v) ∈ F := fun {u v} => by
    rw [fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, G.ne_of_adj (hF h)⟩⟩
  have sub : ∀ {u v} (w : K.Walk u v), w.edges.toFinset ⊆ F := fun w e he => by
    have := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
    induction e with | _ a b => exact adj.mp this
  have le : K ≤ G := fun u v h => hF (adj.mp h)
  by_cases ac : K.IsAcyclic
  · exfalso
    -- the length of a path is at most the number of edges
    let L : Set ℕ := {n | 0 < n ∧ ∃ (u v : V) (w : K.Walk u v), w.IsPath ∧ w.length = n}
    have ne : L.Nonempty := by
      obtain ⟨e, he⟩ := hn
      induction e with
      | _ a b => exact ⟨1, one_pos, a, b, (adj.mpr he).toWalk, by simp [(adj.mpr he).ne], by simp⟩
    have bd : BddAbove L := ⟨F.card, by
      rintro _ ⟨-, u, v, w, hw, rfl⟩
      rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hw.isTrail.edges_nodup]
      exact Finset.card_le_card (sub w)⟩
    obtain ⟨pos, u, v, w, hw, hl⟩ := Nat.sSup_mem ne bd
    -- the only neighbour of `u` is the next vertex of the path
    have only : ∀ x, K.Adj u x → x = w.getVert 1 := by
      intro x hx
      have mem : x ∈ w.support := by
        by_contra h
        have : w.length + 1 ∈ L := ⟨by omega, x, v, .cons hx.symm w, hw.cons h, by simp⟩
        have := le_csSup bd this
        omega
      have p1 : (hx.toWalk).IsPath := by simp [hx.ne]
      have := congrArg Subtype.val ((ac.subsingleton_path u x).elim
        ⟨w.takeUntil x mem, hw.takeUntil mem⟩ ⟨_, p1⟩)
      have l : (w.takeUntil x mem).length = 1 := by
        have := congrArg Walk.length this
        simpa using this
      rw [← w.getVert_length_takeUntil mem, l]
    have first : K.Adj u (w.getVert 1) := by
      have := w.adj_getVert_succ (i := 0) (by omega)
      simpa using this
    have : F.filter (u ∈ ·) = {s(u, w.getVert 1)} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hu⟩
        obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hu
        rw [only x (adj.mpr he)]
      · rintro rfl; exact ⟨adj.mp first, Sym2.mem_mk_left _ _⟩
    have := hE u
    rw [‹F.filter (u ∈ ·) = _›, Finset.card_singleton] at this
    exact absurd this (by decide)
  · obtain ⟨c, w, hw⟩ := not_isAcyclic_iff_exists_isCycle.mp ac
    exact ⟨_, sub w, c, w.mapLe le, hw.mapLe le, fun e => by
      rw [Walk.edges_mapLe_eq_edges, List.mem_toFinset]⟩

/-- A finite set of edges with even degrees is a disjoint union of cycles. -/
theorem decomposition : ∀ (n : ℕ) {F : Finset (Sym2 V)}, F.card = n →
    (F : Set (Sym2 V)) ⊆ G.edgeSet → EvenDegrees F →
    ∃ L : List (Finset (Sym2 V)), (∀ S ∈ L, IsCycleSet G S) ∧ L.Pairwise Disjoint ∧
      ∀ e, e ∈ F ↔ ∃ S ∈ L, e ∈ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hF hE
    by_cases h : F.Nonempty
    · obtain ⟨S, hS, c⟩ := exists_cycle hF hE h
      have even : EvenDegrees (F \ S) := fun v => by
        have e : (F \ S).filter (v ∈ ·) = F.filter (v ∈ ·) \ S.filter (v ∈ ·) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        rw [e, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hS)]
        exact (hE v).tsub (c.even v)
      have lt : (F \ S).card < n := by
        rw [← hn, Finset.card_sdiff_of_subset hS]
        have := c.nonempty.card_pos
        have := Finset.card_le_card hS
        omega
      obtain ⟨L, l1, l2, l3⟩ := ih _ lt rfl
        (fun e he => hF (Finset.mem_sdiff.mp he).1) even
      refine ⟨S :: L, ?_, List.pairwise_cons.mpr ⟨fun T hT => ?_, l2⟩, fun e => ?_⟩
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        exacts [c, l1 T hT]
      · exact Finset.disjoint_left.mpr fun e a b =>
          (Finset.mem_sdiff.mp ((l3 e).mpr ⟨T, hT, b⟩)).2 a
      · rw [List.exists_mem_cons_iff, ← l3 e, Finset.mem_sdiff]
        constructor
        · intro a; by_cases b : e ∈ S
          exacts [.inl b, .inr ⟨a, b⟩]
        · rintro (a | a)
          exacts [hS a, a.1]
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      exact ⟨[], by simp, .nil, by simp [h]⟩

end Arche.Lessons.Percolation.EvenCycles
