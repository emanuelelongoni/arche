import Arche.Lessons.Approximate.Shortcuts

/-!
Tours for distances with the triangle inequality: a shortest tree and a shortest matching of its
odd vertices give tours of length at most `2 opt` and `3/2 opt`. Steps 1 and 2 of the proof are in
`Shortcuts.lean`.
-/

namespace Arche.Lessons.Approximate.MetricTour
open Finset Shortcuts

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Step 4: the odd cities -/

/-- `M` is a perfect matching of `O`: a division of `O` into pairs. -/
def IsMatching (O : Finset X) (M : Finset (Sym2 X)) : Prop :=
  (∀ p ∈ M, ¬ p.IsDiag ∧ ∀ x ∈ p, x ∈ O) ∧ ∀ x ∈ O, ∃! p, p ∈ M ∧ x ∈ p

/-- The first and the second member, the third and the fourth, and so on. -/
def pairs : List X → List (Sym2 X)
  | x :: y :: l => s(x, y) :: pairs l
  | _ => []

omit [Fintype X] in
lemma pairs_matching : ∀ l : List X, l.Nodup → Even l.length →
    IsMatching l.toFinset (pairs l).toFinset
  | [], _, _ => by simp [IsMatching, pairs]
  | [_], _, h => by simp at h
  | a :: b :: l, hn, h => by
    have ih := pairs_matching l (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
      (by simpa [Nat.even_add_one, parity_simps] using h)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨ab, al⟩, bl, -⟩ := hn
    constructor
    · intro p hp
      simp only [pairs, List.toFinset_cons, mem_insert] at hp
      rcases hp with rfl | hp
      · refine ⟨by simpa using ab, fun x hx => ?_⟩
        simp at hx ⊢; tauto
      · refine ⟨(ih.1 p hp).1, fun x hx => ?_⟩
        have := (ih.1 p hp).2 x hx
        simp at this ⊢; tauto
    · intro x hx
      simp only [pairs, List.toFinset_cons, mem_insert, List.mem_toFinset] at hx ⊢
      by_cases hl : x ∈ l
      · obtain ⟨p, hp, u⟩ := ih.2 x (by simpa using hl)
        refine ⟨p, ⟨.inr (by simpa using hp.1), hp.2⟩, ?_⟩
        rintro q ⟨rfl | hq, hx'⟩
        · rcases Sym2.mem_iff.mp hx' with rfl | rfl
          · exact absurd hl al
          · exact absurd hl bl
        · exact u q ⟨by simpa using hq, hx'⟩
      · refine ⟨s(a, b), ⟨.inl rfl, by simp; tauto⟩, ?_⟩
        rintro q ⟨rfl | hq, hx'⟩
        · rfl
        · exact absurd (by simpa using (ih.1 q (by simpa using hq)).2 x hx') hl

omit [Fintype X] [DecidableEq X] in
/-- The two matchings together have all distances of the closed way. -/
lemma two_matchings (D : Distances X) : ∀ (a : X) (l : List X) (z : X), Even (a :: l).length →
    ((pairs (a :: l)).map D.len).sum + ((pairs (l ++ [z])).map D.len).sum =
      way D.d (a :: (l ++ [z]))
  | _, [], _, h => by simp at h
  | a, [b], z, _ => by simp [pairs, way]
  | a, b :: c :: l, z, h => by
    have ih := two_matchings D c l z (by simpa [parity_simps] using h)
    rcases l with _ | ⟨d, l⟩
    · simp at h; exact absurd h (by decide)
    · simp only [pairs, way, List.cons_append, List.map_cons, List.sum_cons, Distances.len_mk]
        at ih ⊢
      omega

/-- A shortest perfect matching of a set of cities costs at most half of a tour. -/
lemma half_tour (D : Distances X) {O : Finset X} (hO : Even #O) {M : Finset (Sym2 X)}
    (best : ∀ M', IsMatching O M' → ∑ p ∈ M, D.len p ≤ ∑ p ∈ M', D.len p)
    (h2 : 2 ≤ Fintype.card X) {l : List X} (hl : IsTour l) :
    2 * ∑ p ∈ M, D.len p ≤ loop D.d l := by
  -- the cities of `O` in the order of the tour
  set o := l.filter (· ∈ O) with ho
  have on : o.Nodup := hl.1.filter _
  have oO : o.toFinset = O := by ext x; simp [ho, hl.2 x]
  have oe : Even o.length := by rw [← List.toFinset_card_of_nodup on, oO]; exact hO
  have short : loop D.e o ≤ loop D.d l := by
    rw [← D.loop_e hl.1 (by rw [tour_length hl]; exact h2)]
    exact loop_sublist D.e_triangle List.filter_sublist
  clear_value o
  rcases o with _ | ⟨a, m⟩
  · have := best ∅ (by simp at oO; subst oO; simp [IsMatching])
    simp at this; simp [sum_eq_zero this]
  have len2 : 2 ≤ (a :: m).length := by
    rcases m with _ | ⟨b, m⟩
    · simp at oe
    · simp
  rw [D.loop_e on len2] at short
  have m1 := best _ (oO ▸ pairs_matching _ on oe)
  have perm : (m ++ [a]).Perm (a :: m) := List.perm_append_singleton a m
  have m2 := best _ (by
    have := pairs_matching (m ++ [a]) (perm.nodup_iff.mpr on) (perm.length_eq ▸ oe)
    rwa [List.toFinset_eq_of_perm _ _ perm, oO] at this)
  have a1 := m1.trans (sum_toFinset_le D.len _)
  have a2 := m2.trans (sum_toFinset_le D.len _)
  have := two_matchings D a m a oe
  have : loop D.d (a :: m) = way D.d (a :: (m ++ [a])) := rfl
  omega

/-- comb.approx.metric-tour.proof. `T` is any shortest tree with all cities as vertices, `opt` is the
smallest length of a tour, and `M` is any shortest perfect matching of the set of the cities
with odd degree in `T`. -/
theorem metricTour (hn : 3 ≤ Fintype.card X) (D : Distances X) (T : SimpleGraph X)
    [DecidableRel T.Adj] (hT : T.IsTree)
    (best : ∀ (T' : SimpleGraph X) [DecidableRel T'.Adj], T'.IsTree → D.weight T ≤ D.weight T')
    {opt : ℕ} (hopt : IsLeast {n | ∃ l, IsTour l ∧ loop D.d l = n} opt) :
    ((∃ l, IsTour l ∧ loop D.d l ≤ 2 * D.weight T) ∧ 2 * D.weight T ≤ 2 * opt) ∧
    Even #{x | Odd (T.degree x)} ∧
    ∀ M, IsMatching {x | Odd (T.degree x)} M →
      (∀ M', IsMatching {x | Odd (T.degree x)} M' → ∑ p ∈ M, D.len p ≤ ∑ p ∈ M', D.len p) →
      (∃ l, IsTour l ∧ loop D.d l ≤ D.weight T + ∑ p ∈ M, D.len p) ∧
      ((D.weight T + ∑ p ∈ M, D.len p : ℕ) : ℚ) ≤ 3 / 2 * opt := by
  have h2 : 2 ≤ Fintype.card X := by omega
  have ne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have lower : D.weight T ≤ opt := by
    obtain ⟨l, hl, rfl⟩ := hopt.1
    obtain ⟨T', _, hT', h⟩ := step1 D hl
    exact (best T' hT').trans h
  have degree (x : X) : #{p ∈ T.edgeFinset | x ∈ p} = T.degree x := by
    rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
  have nondiag : ∀ p ∈ T.edgeFinset, ¬ p.IsDiag := fun p hp =>
    T.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hp)
  -- a family that contains all edges of `T` connects all cities
  have conn {κ : Type _} (F : κ → Sym2 X) (h : ∀ p ∈ T.edgeFinset, ∃ k, F k = p) :
      (SimpleGraph.fromEdgeSet (Set.range F)).Connected := by
    refine hT.connected.mono fun x y hxy => ?_
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨h _ (SimpleGraph.mem_edgeFinset.mpr hxy), hxy.ne⟩
  have evenO : Even #{x | Odd (T.degree x)} := T.even_card_odd_degree_vertices
  refine ⟨⟨?_, by omega⟩, evenO, fun M hM shortest => ⟨?_, ?_⟩⟩
  · -- Step 3: each edge of `T` twice
    obtain ⟨l, hl, h⟩ := step2 h2 D (κ := T.edgeFinset × Bool) (fun k => k.1)
      (fun k => nondiag _ k.1.2) (conn _ fun p hp => ⟨(⟨p, hp⟩, true), rfl⟩) (fun x => by
        have : ({k | x ∈ (k.1 : Sym2 X)} : Finset (T.edgeFinset × Bool)) =
            ({p | x ∈ (p : Sym2 X)} : Finset T.edgeFinset) ×ˢ univ := by ext; simp
        rw [this, card_product, card_univ, Fintype.card_bool]
        exact even_two.mul_left _)
    refine ⟨l, hl, h.trans_eq ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_bool, smul_eq_mul]
    rw [← mul_sum, sum_coe_sort T.edgeFinset D.len, Distances.weight]
  · -- Step 4: the edges of `T` and the pairs of `M`
    obtain ⟨l, hl, h⟩ := step2 h2 D (κ := T.edgeFinset ⊕ M) (Sum.elim (fun p => p) fun p => p)
      (by rintro (p | p); exacts [nondiag _ p.2, (hM.1 _ p.2).1])
      (conn _ fun p hp => ⟨.inl ⟨p, hp⟩, rfl⟩) (fun x => by
        have c1 : #({p | x ∈ (p : Sym2 X)} : Finset T.edgeFinset) = T.degree x := by
          rw [← degree, ← card_map (.subtype _)]; congr 1; ext p; simp [and_comm]
        have c2 : #({p | x ∈ (p : Sym2 X)} : Finset M) = if Odd (T.degree x) then 1 else 0 := by
          rw [← card_map (.subtype _)]
          split_ifs with hx
          · obtain ⟨p, hp, u⟩ := hM.2 x (by simpa using hx)
            rw [card_eq_one]
            refine ⟨p, ?_⟩
            ext q
            simp only [mem_map, mem_filter_univ, Function.Embedding.subtype_apply, Subtype.exists,
              mem_singleton]
            constructor
            · rintro ⟨q', h1, h2, rfl⟩; exact u _ ⟨h1, h2⟩
            · rintro rfl; exact ⟨q, hp.1, hp.2, rfl⟩
          · rw [card_eq_zero, map_eq_empty, filter_eq_empty_iff]
            intro p _ h
            exact hx (by simpa using (hM.1 _ p.2).2 x h)
        have : ({k | x ∈ Sum.elim (fun p : T.edgeFinset => (p : Sym2 X)) (fun p : M => (p : Sym2 X)) k} :
            Finset (T.edgeFinset ⊕ M)) = ({p | x ∈ (p : Sym2 X)} : Finset T.edgeFinset).disjSum
              ({p | x ∈ (p : Sym2 X)} : Finset M) := by ext (p | p) <;> simp
        rw [this, card_disjSum, c1, c2]
        split_ifs with hx
        · exact hx.add_one
        · simpa using hx)
    refine ⟨l, hl, h.trans_eq ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_coe_sort T.edgeFinset D.len, sum_coe_sort M D.len, Distances.weight]
  · obtain ⟨l, hl, e⟩ := hopt.1
    have := half_tour D evenO shortest h2 hl
    rw [e] at this
    have : 2 * (D.weight T + ∑ p ∈ M, D.len p) ≤ 3 * opt := by omega
    have : (2 : ℚ) * ((D.weight T + ∑ p ∈ M, D.len p : ℕ) : ℚ) ≤ 3 * opt := by exact_mod_cast this
    linarith

end Arche.Lessons.Approximate.MetricTour
