import Arche.Lessons.Graphs.Eulerian

open SimpleGraph

namespace Arche.Lessons.First.W9Graphs.OpenEuler

variable {V : Type*} {G : SimpleGraph V}

/-- A walk together with its two ends. -/
abbrev Stroke (G : SimpleGraph V) := (a : V) × (b : V) × G.Walk a b

/-- The edges used by a list of walks, with repetitions. -/
def used (W : List (Stroke G)) : List (Sym2 V) := W.flatMap fun w => w.2.2.edges

/-- The ends of a list of walks. Each walk has two, also when they are the same vertex. -/
def ends (W : List (Stroke G)) : List V := W.flatMap fun w => [w.1, w.2.1]

/-- The walks together use every edge exactly once. -/
def Covers (W : List (Stroke G)) : Prop := (used W).Nodup ∧ ∀ e ∈ G.edgeSet, e ∈ used W

lemma ends_length (W : List (Stroke G)) : (ends W).length = 2 * W.length := by
  induction W with
  | nil => rfl
  | cons w W ih => simp only [ends, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

section Count
variable [DecidableEq V]

/-- Each visit to `x` uses two edges, except that each end uses one less. -/
lemma visits {a b : V} (p : G.Walk a b) (x : V) :
    (p.edges.countP fun e => x ∈ e) + [a, b].count x = 2 * p.support.count x := by
  induction p with
  | nil => simp [List.count_cons]; split_ifs <;> rfl
  | @cons u v w h p ih =>
    have hne := h.ne
    simp only [Walk.edges_cons, Walk.support_cons, List.countP_cons, List.count_cons,
      List.count_nil, beq_iff_eq, decide_eq_true_eq, Sym2.mem_iff] at ih ⊢
    grind

/-- Step 1: the edges at `x` and the ends at `x` have the same parity. -/
lemma family_even (W : List (Stroke G)) (x : V) :
    Even (((used W).countP fun e => x ∈ e) + (ends W).count x) := by
  induction W with
  | nil => simp [used, ends]
  | cons w W ih =>
    have h : Even _ := ⟨_, (visits w.2.2 x).trans (two_mul _)⟩
    have := h.add ih
    simp only [used, ends, List.flatMap_cons, List.countP_append, List.count_append] at this ⊢
    convert this using 1
    ring

omit [DecidableEq V] in
lemma used_sub (W : List (Stroke G)) {e : Sym2 V} (h : e ∈ used W) : e ∈ G.edgeSet := by
  obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
  exact w.2.2.edges_subset_edgeSet hw

variable [Fintype V] [DecidableRel G.Adj]

/-- The edges at `x` are counted by the degree. -/
lemma degree_eq {l : List (Sym2 V)} (nd : l.Nodup) (hl : ∀ e, e ∈ l ↔ e ∈ G.edgeSet) (x : V) :
    (l.countP fun e => x ∈ e) = G.degree x := by
  rw [← card_incidenceFinset_eq_degree, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext e
  simp [incidenceFinset_eq_filter, hl]

/-- Step 1: `d(x)` is odd exactly if the number of ends at `x` is odd. -/
lemma odd_iff {W : List (Stroke G)} (hW : Covers W) (x : V) :
    Odd (G.degree x) ↔ Odd ((ends W).count x) := by
  have h := family_even W x
  rw [degree_eq hW.1 (fun e => ⟨used_sub W, hW.2 e⟩)] at h
  grind

/-- Step 1, part (b). -/
lemma partB {k : ℕ} (hk : (Finset.univ.filter fun x => Odd (G.degree x)).card = 2 * k)
    {W : List (Stroke G)} (hW : Covers W) :
    k ≤ W.length ∧ (W.length = k → (ends W).Nodup ∧ ∀ x, x ∈ ends W ↔ Odd (G.degree x)) := by
  set O := Finset.univ.filter fun x => Odd (G.degree x) with hO
  have sub : O ⊆ (ends W).toFinset := by
    intro x hx
    have := (odd_iff hW x).mp (Finset.mem_filter.mp hx).2
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp this.pos)
  have h1 := Finset.card_le_card sub
  have h2 := (ends W).toFinset_card_le
  have h3 := ends_length W
  refine ⟨by omega, fun h => ?_⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have len : (ends W).toFinset.card = (ends W).length := by omega
  refine ⟨Multiset.coe_nodup.mp (Multiset.toFinset_card_eq_card_iff_nodup.mp len), fun x => ?_⟩
  rw [← List.mem_toFinset, ← eq]
  simp [hO]

end Count

/-! Step 2: the repaired graph. -/
section Repair
variable {k : ℕ} (x y : Fin k → V)

/-- For each `i` a new vertex `z i`, joined with `x i` and `y i`. -/
def repaired (G : SimpleGraph V) (x y : Fin k → V) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr i => a = x i ∨ a = y i
    | .inr i, .inl a => a = x i ∨ a = y i
    | .inr _, .inr _ => False
  symm := ⟨by rintro (a | i) (b | j) h; exacts [(show G.Adj a b from h).symm, h, h, h]⟩
  loopless := ⟨by rintro (a | i) h; exacts [G.loopless.irrefl a h, h]⟩

open Classical in
lemma nbr_new [Fintype V] (i : Fin k) :
    (repaired G x y).neighborFinset (.inr i) = {.inl (x i), .inl (y i)} := by
  ext v
  rw [mem_neighborFinset]
  rcases v with b | j
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]; exact Iff.rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self]; exact Iff.rfl

lemma repaired_connected (hc : G.Connected) : (repaired G x y).Connected := by
  obtain ⟨o⟩ := hc.nonempty
  have old (a : V) : (repaired G x y).Reachable (.inl o) (.inl a) :=
    (hc o a).map ⟨Sum.inl, fun h => h⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl o, ?_⟩
  rintro (a | i)
  · exact old a
  · exact (old (x i)).trans (Adj.reachable (show (repaired G x y).Adj _ _ from Or.inl rfl))

open Classical in
lemma repaired_even [Fintype V]
    (inj : Function.Injective (Sum.elim x y))
    (odd : ∀ a, Odd (G.degree a) ↔ a ∈ Set.range (Sum.elim x y)) (v : V ⊕ Fin k) :
    Even ((repaired G x y).degree v) := by
  have hxy (i j) : x i ≠ y j := fun h => Sum.inl_ne_inr (inj (a₁ := .inl i) (a₂ := .inr j) h)
  rcases v with a | i
  · have h : (repaired G x y).neighborFinset (.inl a) =
        (G.neighborFinset a).disjSum (Finset.univ.filter fun i => a = x i ∨ a = y i) := by
      ext v
      rw [mem_neighborFinset]
      rcases v with b | i
      · rw [Finset.inl_mem_disjSum, mem_neighborFinset]; exact Iff.rfl
      · rw [Finset.inr_mem_disjSum, Finset.mem_filter]
        exact (and_iff_right (Finset.mem_univ i)).symm
    rw [← card_neighborFinset_eq_degree, h, Finset.card_disjSum, card_neighborFinset_eq_degree]
    by_cases ha : Odd (G.degree a)
    · obtain ⟨j, hj⟩ := (odd a).mp ha
      have : (Finset.univ.filter fun i => a = x i ∨ a = y i).card = 1 := by
        rw [Finset.card_eq_one]
        rcases j with j | j <;> refine ⟨j, ?_⟩ <;> ext i <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] <;>
          constructor
        · rintro (h | h)
          · exact Sum.inl_injective (inj (a₁ := .inl i) (a₂ := .inl j) (h.symm.trans hj.symm))
          · exact absurd (hj.trans h) (hxy _ _)
        · rintro rfl; exact Or.inl hj.symm
        · rintro (h | h)
          · exact absurd (h.symm.trans hj.symm) (hxy _ _)
          · exact Sum.inr_injective (inj (a₁ := .inr i) (a₂ := .inr j) (h.symm.trans hj.symm))
        · rintro rfl; exact Or.inr hj.symm
      rw [this]
      exact ha.add_one
    · have : (Finset.univ.filter fun i => a = x i ∨ a = y i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro i - (h | h)
        · exact ha ((odd a).mpr ⟨.inl i, h.symm⟩)
        · exact ha ((odd a).mpr ⟨.inr i, h.symm⟩)
      rw [this]
      simpa using ha
  · rw [← card_neighborFinset_eq_degree, nbr_new, Finset.card_pair (by simpa using hxy i i)]
    exact even_two

open Classical in
/-- Cut a walk that ends at a new vertex wherever it passes a new vertex. The pieces are walks in
`G`; they use each old edge as often as the walk does. -/
lemma cut {u v : V ⊕ Fin k} (p : (repaired G x y).Walk u v) (hv : v.isRight) :
    match u with
    | .inl a => ∃ (b : V) (w : G.Walk a b) (W : List (Stroke G)),
        (∀ e, (used (⟨a, b, w⟩ :: W)).count e = p.edges.count (e.map Sum.inl)) ∧
        W.length + 1 = p.support.countP Sum.isRight
    | .inr _ => ∃ W : List (Stroke G),
        (∀ e, (used W).count e = p.edges.count (e.map Sum.inl)) ∧
        W.length + 1 = p.support.countP Sum.isRight := by
  have newEdge (e : Sym2 V) (a : V) (i : Fin k) :
      s(Sum.inl a, Sum.inr i) ≠ e.map (Sum.inl : V → V ⊕ Fin k) := by
    induction e using Sym2.inductionOn with | _ b c => simp
  induction p with
  | @nil u =>
    rcases u with a | i
    · simp at hv
    · exact ⟨[], by simp [used], by simp⟩
  | @cons u w v h p ih =>
    specialize ih hv
    rcases u with a | i <;> rcases w with b | j
    · obtain ⟨c, w, W, h1, h2⟩ := ih
      have h' : G.Adj a b := h
      refine ⟨c, .cons h' w, W, fun e => ?_, by simpa using h2⟩
      have h1 := h1 e
      have inj : s(Sum.inl a, Sum.inl b) = e.map (Sum.inl : V → V ⊕ Fin k) ↔ s(a, b) = e :=
        (Sym2.map.injective Sum.inl_injective).eq_iff (a := s(a, b))
      simp only [used, List.flatMap_cons, Walk.edges_cons, List.cons_append, List.count_cons,
        beq_iff_eq, inj] at h1 ⊢
      rw [h1]
    · obtain ⟨W, h1, h2⟩ := ih
      refine ⟨a, .nil, W, fun e => ?_, by simpa using h2⟩
      simpa [used, List.count_cons, newEdge] using h1 e
    · obtain ⟨c, w, W, h1, h2⟩ := ih
      refine ⟨⟨b, c, w⟩ :: W, fun e => ?_, ?_⟩
      swap
      · rw [Walk.support_cons, List.countP_cons_of_pos rfl, ← h2, List.length_cons]
      rw [h1, Walk.edges_cons, List.count_cons, Sym2.eq_swap]
      simp [newEdge]
    · exact h.elim

open Classical in
lemma count_new (l : List (V ⊕ Fin k)) :
    l.countP Sum.isRight = ∑ i, l.count (.inr i) := by
  induction l with
  | nil => simp
  | cons v l ih => 
    rcases v with a | j
    · simpa [List.count_cons] using ih
    · rw [List.countP_cons_of_pos rfl, ih]
      simp [List.count_cons, Finset.sum_add_distrib]

end Repair

open Classical in
/-- Step 2, part (a). -/
lemma partA [Fintype V] (hc : G.Connected) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : (Finset.univ.filter fun x => Odd (G.degree x)).card = 2 * k) :
    ∃ W : List (Stroke G), Covers W ∧ W.length = k := by
  -- the pairs `x i`, `y i`
  have e : Fin k ⊕ Fin k ≃ {x // x ∈ Finset.univ.filter fun x => Odd (G.degree x)} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]; omega)
  let x : Fin k → V := fun i => e (.inl i)
  let y : Fin k → V := fun i => e (.inr i)
  have hel : Sum.elim x y = fun j => (e j : V) := by ext (i | i) <;> rfl
  have inj : Function.Injective (Sum.elim x y) := by
    rw [hel]; exact Subtype.val_injective.comp e.injective
  have odd (a) : Odd (G.degree a) ↔ a ∈ Set.range (Sum.elim x y) := by
    rw [hel]
    constructor
    · intro h
      exact ⟨e.symm ⟨a, by simpa using h⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.mp (e j).2).2
  -- the closed walk, begun at the first new vertex
  obtain ⟨o, p, hp⟩ := (Graphs.Eulerian.circuit (repaired_connected x y hc)).mpr
    (repaired_even x y inj odd)
  let z : Fin k := ⟨0, hk1⟩
  have hz : (Sum.inr z : V ⊕ Fin k) ∈ p.support :=
    p.snd_mem_support_of_mem_edges (t := Sum.inl (x z)) (hp.mem_edges_iff.mpr (Or.inl rfl))
  let q := p.rotate _ hz
  have qnd : q.edges.Nodup := (p.rotate_edges _ hz).perm.nodup_iff.mpr hp.isTrail.edges_nodup
  have qmem (f) : f ∈ q.edges ↔ f ∈ (repaired G x y).edgeSet :=
    (p.rotate_edges _ hz).perm.mem_iff.trans hp.mem_edges_iff
  -- it passes each new vertex once
  have once (i : Fin k) : q.support.count (.inr i) = 1 + if z = i then 1 else 0 := by
    have h1 := visits q (.inr i)
    have h3 : x i ≠ y i := fun h => Sum.inl_ne_inr (inj (a₁ := .inl i) (a₂ := .inr i) h)
    rw [degree_eq qnd qmem, ← card_neighborFinset_eq_degree, nbr_new,
      Finset.card_pair (by simpa using h3)] at h1
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Sum.inr.injEq] at h1
    refine Nat.eq_of_mul_eq_mul_left two_pos ((Eq.trans ?_ h1.symm).trans ?_)
    · congr!
    · split_ifs <;> rfl
  obtain ⟨W, h1, h2⟩ := cut x y q rfl
  rw [count_new, Finset.sum_congr rfl (fun i _ => once i), Finset.sum_add_distrib] at h2
  refine ⟨W, ⟨List.nodup_iff_count_le_one.mpr fun f => ?_, fun f hf => ?_⟩, by simpa using h2⟩
  · rw [h1]; exact List.nodup_iff_count_le_one.mp qnd _
  · rw [← List.count_pos_iff, h1, List.count_pos_iff, qmem]
    induction f using Sym2.inductionOn with | _ a b => exact hf

lemma covers_single [DecidableEq V] {a b : V} {p : G.Walk a b} :
    Covers [⟨a, b, p⟩] ↔ p.IsEulerian := by
  constructor
  · intro h
    refine (Walk.isTrail_def _ |>.mpr ?_).isEulerian_of_forall_mem fun e he => ?_
    · simpa [used] using h.1
    · simpa [used] using h.2 e he
  · intro h
    exact ⟨by simpa [used] using h.isTrail.edges_nodup,
      fun e he => by simpa [used] using h.mem_edges_iff.mpr he⟩

/-- Step 3: the ends of one walk with different ends are the vertices of odd degree. -/
lemma single_ends [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {a b : V} (hab : a ≠ b)
    {p : G.Walk a b} (hp : p.IsEulerian) (x : V) : Odd (G.degree x) ↔ x = a ∨ x = b := by
  rw [odd_iff (covers_single.mpr hp)]
  simp only [ends, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons,
    List.count_nil, beq_iff_eq]
  by_cases h1 : a = x <;> by_cases h2 : b = x <;> simp_all [eq_comm]

/-- comb.walks.open-euler.proof: parts (a) and (b), the case of one walk, and the parity of the
number of vertices of odd degree. -/
theorem open_euler [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (G.Connected → ∀ k, 1 ≤ k → (Finset.univ.filter fun x => Odd (G.degree x)).card = 2 * k →
      (∃ W : List (Stroke G), Covers W ∧ W.length = k) ∧
      ∀ W : List (Stroke G), Covers W → k ≤ W.length ∧
        (W.length = k → (ends W).Nodup ∧ ∀ x, x ∈ ends W ↔ Odd (G.degree x))) ∧
    (G.Connected → ((∃ (a b : V) (p : G.Walk a b), a ≠ b ∧ p.IsEulerian) ↔
      (Finset.univ.filter fun x => Odd (G.degree x)).card = 2)) ∧
    Even (Finset.univ.filter fun x => Odd (G.degree x)).card := by
  have A (hc : G.Connected) (k : ℕ) (h1 : 1 ≤ k)
      (hk : (Finset.univ.filter fun x => Odd (G.degree x)).card = 2 * k) :
      ∃ W : List (Stroke G), Covers W ∧ W.length = k :=
    partA hc h1 (by convert hk)
  refine ⟨fun hc k h1 hk => ⟨A hc k h1 hk, fun W => partB hk⟩, fun hc => ⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨a, b, p, hab, hp⟩
    rw [← Finset.card_pair hab]
    congr 1
    ext x
    simp [single_ends hab hp]
  · obtain ⟨W, hW, hl⟩ := A hc 1 le_rfl h
    have := ((partB (k := 1) h hW).2 hl).1
    obtain ⟨⟨a, b, p⟩, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨a, b, p, by simpa [ends] using this, covers_single.mp hW⟩
  · exact G.even_card_odd_degree_vertices

end Arche.Lessons.First.W9Graphs.OpenEuler
