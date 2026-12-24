import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Arche.Lessons.First.W9Graphs.SelfComplementary

/-!
# All graphs with four vertices

The list has eleven graphs. The number of edges and the degrees tell them apart. That nothing is
missing is shown by the number of edges: at most two, then three, where the degrees determine the
graph, and then more than three by the complement.
-/

namespace Arche.Lessons.First.W9Graphs.FourPoints

open Finset SimpleGraph

/-! ### The list -/

/-- The edges of the eleven graphs. In this order the graphs number `i` and `10 - i` are complements
of each other, except for `i = 5`. -/
def edges : Fin 11 → List (Fin 4 × Fin 4) :=
  ![[], [(0, 1)],
    [(0, 1), (1, 2)], [(0, 1), (2, 3)],
    -- a vertex joined to the three others, the path, a triangle with a separate vertex
    [(0, 1), (0, 2), (0, 3)], [(0, 1), (1, 2), (2, 3)], [(1, 2), (1, 3), (2, 3)],
    [(0, 2), (0, 3), (1, 2), (1, 3)], [(0, 2), (0, 3), (1, 3), (2, 3)],
    [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]]

/-- The graph number `i` of the list. -/
def graph (i : Fin 11) : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ edges i ∨ (y, x) ∈ edges i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (i : Fin 11) : DecidableRel (graph i).Adj := fun _ _ => by unfold graph; infer_instance

lemma edge_numbers : ∀ i, #(graph i).edgeFinset = (![0, 1, 2, 2, 3, 3, 3, 4, 4, 5, 6] : _ → ℕ) i := by
  decide

lemma complements : ∀ i, i ≠ 5 → (graph i)ᶜ = graph i.rev := by
  have h : ∀ i, i ≠ 5 → ∀ x y, (graph i)ᶜ.Adj x y ↔ (graph i.rev).Adj x y := by decide
  intro i hi
  ext x y
  exact h i hi x y

/-! ### Isomorphisms -/

variable {G : SimpleGraph (Fin 4)}

/-- `a, b, c, d` are the four vertices. -/
abbrev All (a b c d : Fin 4) : Prop := [a, b, c, d].Nodup

/-- An isomorphism is checked on the six pairs. -/
lemma iso_of {i : Fin 11} {a b c d : Fin 4} (all : All a b c d)
    (ab : (graph i).Adj 0 1 ↔ G.Adj a b) (ac : (graph i).Adj 0 2 ↔ G.Adj a c)
    (ad : (graph i).Adj 0 3 ↔ G.Adj a d) (bc : (graph i).Adj 1 2 ↔ G.Adj b c)
    (bd : (graph i).Adj 1 3 ↔ G.Adj b d) (cd : (graph i).Adj 2 3 ↔ G.Adj c d) :
    Nonempty (G ≃g graph i) := by
  have inj : Function.Injective ![a, b, c, d] := by
    clear * - all; revert a b c d; decide
  refine ⟨(RelIso.symm ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), ?_⟩ :
    G ≃g graph i)⟩
  intro x y
  fin_cases x <;> fin_cases y <;>
    simp [ab, ac, ad, bc, bd, cd, adj_comm _ (1 : Fin 4) 0, adj_comm _ (2 : Fin 4) 0,
      adj_comm _ (3 : Fin 4) 0, adj_comm _ (2 : Fin 4) 1, adj_comm _ (3 : Fin 4) 1,
      adj_comm _ (3 : Fin 4) 2, adj_comm _ b a, adj_comm _ c a, adj_comm _ d a, adj_comm _ c b,
      adj_comm _ d b, adj_comm _ d c]

/-- Two graphs are isomorphic if their complements are. -/
lemma of_compl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : Gᶜ ≃g Hᶜ) :
    Nonempty (G ≃g H) := by
  refine ⟨⟨e.toEquiv, fun {x y} => ?_⟩⟩
  have h := e.map_adj_iff (v := x) (w := y)
  simp only [compl_adj, ne_eq, e.injective.eq_iff] at h
  by_cases eq : x = y
  · subst eq; simp
  · exact not_iff_not.mp (by simpa [eq] using h)

/-! ### Step 1: at most two edges -/

lemma others : ∀ a b : Fin 4, a ≠ b → ∃ c d, All a b c d := by decide

lemma other : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∃ d, All a b c d := by decide

lemma no_edge [DecidableRel G.Adj] (h : #G.edgeFinset = 0) : Nonempty (G ≃g graph 0) := by
  have none (x y) : ¬G.Adj x y := by
    rw [← mem_edgeSet, ← mem_edgeFinset, card_eq_zero.mp h]
    simp
  exact iso_of (a := 0) (b := 1) (c := 2) (d := 3) (by decide) (iff_of_false (by decide) (none _ _))
    (iff_of_false (by decide) (none _ _)) (iff_of_false (by decide) (none _ _))
    (iff_of_false (by decide) (none _ _)) (iff_of_false (by decide) (none _ _))
    (iff_of_false (by decide) (none _ _))

lemma one_edge [DecidableRel G.Adj] (h : #G.edgeFinset = 1) : Nonempty (G ≃g graph 1) := by
  obtain ⟨e, he⟩ := card_eq_one.mp h
  induction e with
  | _ a b =>
    have adj (x y) : G.Adj x y ↔ s(x, y) = s(a, b) := by
      rw [← mem_edgeSet, ← mem_edgeFinset, he, mem_singleton]
    have ab : a ≠ b := ((adj a b).mpr rfl).ne
    obtain ⟨c, d, all⟩ := others a b ab
    refine iso_of all ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [adj] <;> clear * - all <;> revert a b c d <;>
      decide

/-- Two edges `ab` and `ac` that share a vertex. -/
lemma two_sharing {a b c : Fin 4} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (adj : ∀ x y, G.Adj x y ↔ s(x, y) = s(a, b) ∨ s(x, y) = s(a, c)) :
    Nonempty (G ≃g graph 2) := by
  obtain ⟨d, all⟩ := other b a c ab.symm bc ac
  refine iso_of all ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [adj] <;> clear * - all <;> revert a b c d <;> decide

/-- Two edges share a vertex or do not. -/
lemma two_edges [DecidableRel G.Adj] (h : #G.edgeFinset = 2) :
    Nonempty (G ≃g graph 2) ∨ Nonempty (G ≃g graph 3) := by
  obtain ⟨e, f, ne, he⟩ := card_eq_two.mp h
  induction e with
  | _ a b =>
  induction f with
  | _ c d =>
    have adj (x y) : G.Adj x y ↔ s(x, y) = s(a, b) ∨ s(x, y) = s(c, d) := by
      rw [← mem_edgeSet, ← mem_edgeFinset, he, mem_insert, mem_singleton]
    have ab : a ≠ b := ((adj a b).mpr (.inl rfl)).ne
    have cd : c ≠ d := ((adj c d).mpr (.inr rfl)).ne
    by_cases ac : a = c
    · subst ac
      exact .inl (two_sharing ab cd (fun h => ne (by rw [h])) adj)
    by_cases ad : a = d
    · subst ad
      exact .inl (two_sharing ab cd.symm (fun h => ne (by rw [h, Sym2.eq_swap]))
        (by simpa only [Sym2.eq_swap (a := c)] using adj))
    by_cases bc : b = c
    · subst bc
      exact .inl (two_sharing ab.symm cd ad (by simpa only [Sym2.eq_swap (a := a)] using adj))
    by_cases bd : b = d
    · subst bd
      exact .inl (two_sharing ab.symm cd.symm ac
        (by simpa only [Sym2.eq_swap (a := a), Sym2.eq_swap (a := c)] using adj))
    have all : All a b c d := by simp [*]
    refine .inr (iso_of all ?_ ?_ ?_ ?_ ?_ ?_) <;> rw [adj] <;> clear * - all <;>
      revert a b c d <;> decide

/-! ### Step 2: three edges -/

/-- `1` for an edge, `0` for a pair that is not joined. -/
def joined (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (x y : Fin 4) : ℕ :=
  if G.Adj x y then 1 else 0

lemma joined_le [DecidableRel G.Adj] (x y) : joined G x y ≤ 1 := by unfold joined; split <;> simp

lemma joined_one [DecidableRel G.Adj] {x y} : G.Adj x y ↔ joined G x y = 1 := by simp [joined]

lemma joined_comm [DecidableRel G.Adj] (x y) : joined G x y = joined G y x := by
  simp [joined, adj_comm]

lemma sum_all {a b c d : Fin 4} (all : All a b c d) (f : Fin 4 → ℕ) :
    ∑ v, f v = f a + f b + f c + f d := by
  have h : ∀ a b c d : Fin 4, All a b c d → (univ : Finset (Fin 4)) = {a, b, c, d} := by decide
  simp only [All, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at all
  rw [h a b c d (by simp [All, *])]
  rw [sum_insert (by simp [*]), sum_insert (by simp [*]), sum_insert (by simp [*]), sum_singleton]
  ring

/-- The degree of a vertex counts its neighbours among the three others. -/
lemma degree {a b c d : Fin 4} [DecidableRel G.Adj] (all : All a b c d) :
    G.degree a = joined G a b + joined G a c + joined G a d := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  rw [sum_all all]
  simp [joined]

/-- The four degrees, and their sum for a graph with three edges. -/
lemma degrees_three {a b c d : Fin 4} [DecidableRel G.Adj] (h : #G.edgeFinset = 3)
    (all : All a b c d) :
    G.degree a = joined G a b + joined G a c + joined G a d ∧
    G.degree b = joined G a b + joined G b c + joined G b d ∧
    G.degree c = joined G a c + joined G b c + joined G c d ∧
    G.degree d = joined G a d + joined G b d + joined G c d ∧
    G.degree a + G.degree b + G.degree c + G.degree d = 6 := by
  refine ⟨degree all, ?_, ?_, ?_, ?_⟩
  · rw [joined_comm a b]; exact degree (by clear * - all; revert a b c d; decide)
  · rw [joined_comm a c, joined_comm b c]; exact degree (by clear * - all; revert a b c d; decide)
  · rw [joined_comm a d, joined_comm b d, joined_comm c d]
    exact degree (by clear * - all; revert a b c d; decide)
  · rw [← sum_all all (fun v => G.degree v), sum_degrees_eq_twice_card_edges, h]

/-- If a vertex has degree `3`, all edges end there. -/
lemma star [DecidableRel G.Adj] (h : #G.edgeFinset = 3) {a : Fin 4} (ha : G.degree a = 3) :
    Nonempty (G ≃g graph 4) := by
  have ex : ∀ a : Fin 4, ∃ b c d, All a b c d := by decide
  obtain ⟨b, c, d, all⟩ := ex a
  obtain ⟨da, db, dc, dd, sum⟩ := degrees_three h all
  have ab := joined_le (G := G) a b
  have ac := joined_le (G := G) a c
  have ad := joined_le (G := G) a d
  refine iso_of all (iff_of_true (by decide) ?_) (iff_of_true (by decide) ?_)
    (iff_of_true (by decide) ?_) (iff_of_false (by decide) ?_) (iff_of_false (by decide) ?_)
    (iff_of_false (by decide) ?_) <;> rw [joined_one] <;> omega

/-- The degrees `2, 2, 2, 0`: the three vertices of degree `2` are neighbours of each other. -/
lemma triangle [DecidableRel G.Adj] (h : #G.edgeFinset = 3) (le : ∀ v, G.degree v ≤ 2) {a : Fin 4}
    (ha : G.degree a = 0) : Nonempty (G ≃g graph 6) := by
  have ex : ∀ a : Fin 4, ∃ b c d, All a b c d := by decide
  obtain ⟨b, c, d, all⟩ := ex a
  obtain ⟨da, db, dc, dd, sum⟩ := degrees_three h all
  have two : G.degree b = 2 ∧ G.degree c = 2 ∧ G.degree d = 2 := by
    have := le b; have := le c; have := le d
    omega
  have bc := joined_le (G := G) b c
  have bd := joined_le (G := G) b d
  have cd := joined_le (G := G) c d
  refine iso_of all (iff_of_false (by decide) ?_) (iff_of_false (by decide) ?_)
    (iff_of_false (by decide) ?_) (iff_of_true (by decide) ?_) (iff_of_true (by decide) ?_)
    (iff_of_true (by decide) ?_) <;> rw [joined_one] <;> omega

/-- The degrees `2, 2, 1, 1`: a path. -/
lemma path [DecidableRel G.Adj] (h : #G.edgeFinset = 3) {x y u v : Fin 4} (all : All x y u v)
    (hx : G.degree x = 2) (hy : G.degree y = 2) (hu : G.degree u = 1) (hv : G.degree v = 1) :
    Nonempty (G ≃g graph 5) := by
  obtain ⟨dx, dy, du, dv, -⟩ := degrees_three h all
  have xy := joined_le (G := G) x y
  have xu := joined_le (G := G) x u
  have xv := joined_le (G := G) x v
  have yu := joined_le (G := G) y u
  have yv := joined_le (G := G) y v
  -- If `x` and `y` were not neighbours, both would be neighbours of `u`.
  have edge : joined G x y = 1 := by
    by_contra no
    have h1 : joined G x u = 1 := by omega
    have h2 : joined G y u = 1 := by omega
    omega
  -- Each of `x` and `y` has one more neighbour, and not the same one.
  have more : (joined G x u = 1 ∧ joined G y v = 1 ∧ joined G x v = 0 ∧ joined G y u = 0) ∨
      (joined G x v = 1 ∧ joined G y u = 1 ∧ joined G x u = 0 ∧ joined G y v = 0) := by omega
  have uv : joined G u v = 0 := by omega
  rcases more with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have all' : All u x y v := by clear * - all; revert x y u v; decide
    refine iso_of all' (iff_of_true (by decide) ?_) (iff_of_false (by decide) ?_)
      (iff_of_false (by decide) ?_) (iff_of_true (by decide) ?_) (iff_of_false (by decide) ?_)
      (iff_of_true (by decide) ?_) <;> rw [joined_one] <;>
      simp [joined_comm u x, joined_comm u y, *]
  · have all' : All v x y u := by clear * - all; revert x y u v; decide
    refine iso_of all' (iff_of_true (by decide) ?_) (iff_of_false (by decide) ?_)
      (iff_of_false (by decide) ?_) (iff_of_true (by decide) ?_) (iff_of_false (by decide) ?_)
      (iff_of_true (by decide) ?_) <;> rw [joined_one] <;>
      simp [joined_comm v x, joined_comm v y, joined_comm v u, *]

/-- Four numbers `1` or `2` with the sum `6` are `2, 2, 1, 1` in some order. -/
lemma two_two_one_one (f : Fin 4 → ℕ) (pos : ∀ v, f v ≠ 0) (le : ∀ v, f v ≤ 2)
    (sum : f 0 + f 1 + f 2 + f 3 = 6) :
    ∃ x y u v, All x y u v ∧ f x = 2 ∧ f y = 2 ∧ f u = 1 ∧ f v = 1 := by
  have one (v) : f v = 1 ∨ f v = 2 := by have := pos v; have := le v; omega
  rcases one 0 with h0 | h0 <;> rcases one 1 with h1 | h1 <;> rcases one 2 with h2 | h2 <;>
    rcases one 3 with h3 | h3 <;> first
    | omega
    | exact ⟨0, 1, 2, 3, by decide, h0, h1, h2, h3⟩
    | exact ⟨0, 2, 1, 3, by decide, h0, h2, h1, h3⟩
    | exact ⟨0, 3, 1, 2, by decide, h0, h3, h1, h2⟩
    | exact ⟨1, 2, 0, 3, by decide, h1, h2, h0, h3⟩
    | exact ⟨1, 3, 0, 2, by decide, h1, h3, h0, h2⟩
    | exact ⟨2, 3, 0, 1, by decide, h2, h3, h0, h1⟩

lemma three_edges [DecidableRel G.Adj] (h : #G.edgeFinset = 3) :
    Nonempty (G ≃g graph 4) ∨ Nonempty (G ≃g graph 5) ∨ Nonempty (G ≃g graph 6) := by
  by_cases three : ∃ a, G.degree a = 3
  · obtain ⟨a, ha⟩ := three
    exact .inl (star h ha)
  have le (v) : G.degree v ≤ 2 := by
    have lt := G.degree_lt_card_verts v
    have ne : G.degree v ≠ 3 := fun hv => three ⟨v, hv⟩
    rw [Fintype.card_fin] at lt
    omega
  by_cases zero : ∃ a, G.degree a = 0
  · obtain ⟨a, ha⟩ := zero
    exact .inr (.inr (triangle h le ha))
  obtain ⟨x, y, u, v, all, hx, hy, hu, hv⟩ := two_two_one_one (fun v => G.degree v)
    (fun v hv => zero ⟨v, hv⟩) le (degrees_three h (by decide)).2.2.2.2
  exact .inr (.inl (path h all hx hy hu hv))

/-! ### Step 3: more than three edges, and nothing is missing -/

lemma few_edges [DecidableRel G.Adj] (h : #G.edgeFinset ≤ 2) : ∃ i, Nonempty (G ≃g graph i) := by
  obtain h | h | h : #G.edgeFinset = 0 ∨ #G.edgeFinset = 1 ∨ #G.edgeFinset = 2 := by omega
  · exact ⟨0, no_edge h⟩
  · exact ⟨1, one_edge h⟩
  · rcases two_edges h with e | e
    exacts [⟨2, e⟩, ⟨3, e⟩]

lemma some_graph (G : SimpleGraph (Fin 4)) : ∃ i, Nonempty (G ≃g graph i) := by
  classical
  have six := SelfComplementary.edges_add_edges G
  rw [Fintype.card_fin, show Nat.choose 4 2 = 6 from rfl] at six
  obtain h | h | h : #G.edgeFinset ≤ 2 ∨ #G.edgeFinset = 3 ∨ #Gᶜ.edgeFinset ≤ 2 := by omega
  · exact few_edges h
  · rcases three_edges h with e | e | e
    exacts [⟨4, e⟩, ⟨5, e⟩, ⟨6, e⟩]
  · obtain ⟨i, ⟨e⟩⟩ := few_edges h
    have hi : i ≠ 5 := by
      rintro rfl
      have := e.card_edgeFinset_eq
      rw [edge_numbers] at this
      simp at this
      omega
    refine ⟨i.rev, of_compl ?_⟩
    rw [← complements i hi, compl_compl]
    exact e

/-! ### Nothing occurs twice -/

/-- The degrees, up to the order. -/
def degrees (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Multiset ℕ :=
  univ.val.map fun v => G.degree v

lemma degrees_eq {G H : SimpleGraph (Fin 4)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : degrees G = degrees H := by
  have h : (fun v => G.degree v) = (fun v => H.degree v) ∘ e := by
    funext v
    exact (e.degree_eq v).symm
  rw [degrees, h, ← Multiset.map_map, degrees]
  congr 1
  exact Multiset.map_univ_val_equiv e.toEquiv

/-- Among the graphs with at most three edges, those with equally many edges have different
degrees. -/
lemma differ : ∀ i j : Fin 11, i ≤ 6 → j ≤ 6 → #(graph i).edgeFinset = #(graph j).edgeFinset →
    degrees (graph i) = degrees (graph j) → i = j := by
  simp only [edge_numbers]
  decide

lemma only_graph {i j : Fin 11} (e : graph i ≃g graph j) : i = j := by
  have number := e.card_edgeFinset_eq
  have side : ∀ i j : Fin 11, (![0, 1, 2, 2, 3, 3, 3, 4, 4, 5, 6] : _ → ℕ) i =
      (![0, 1, 2, 2, 3, 3, 3, 4, 4, 5, 6] : _ → ℕ) j →
      (i ≤ 6 ∧ j ≤ 6) ∨ (i.rev ≤ 6 ∧ j.rev ≤ 6 ∧ i.rev ≠ 5 ∧ j.rev ≠ 5) := by decide
  rcases side i j (by simpa only [edge_numbers] using number) with ⟨hi, hj⟩ | ⟨hi, hj, i5, j5⟩
  · exact differ i j hi hj number (degrees_eq e)
  · -- more than three edges: go to the complements
    have e' : Nonempty (graph i.rev ≃g graph j.rev) := by
      apply of_compl
      rw [complements _ i5, complements _ j5, Fin.rev_rev, Fin.rev_rev]
      exact e
    obtain ⟨e'⟩ := e'
    exact Fin.rev_injective (differ _ _ hi hj e'.card_edgeFinset_eq (degrees_eq e'))

/-! ### Step 4: isomorphic to the complement -/

/-- The complement of the path `a, b, c, d` is the path `b, d, a, c`. -/
lemma path_complement : Nonempty (graph 5 ≃g (graph 5)ᶜ) := by
  obtain ⟨e⟩ := iso_of (G := (graph 5)ᶜ) (i := 5) (a := 1) (b := 3) (c := 0) (d := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨e.symm⟩

lemma only_path {i : Fin 11} (e : graph i ≃g (graph i)ᶜ) : i = 5 := by
  -- Such a graph has three edges.
  have six := SelfComplementary.edges_add_edges (graph i)
  rw [← e.card_edgeFinset_eq, Fintype.card_fin, show Nat.choose 4 2 = 6 from rfl] at six
  have three : #(graph i).edgeFinset = 3 := by omega
  have cases : ∀ i : Fin 11, (![0, 1, 2, 2, 3, 3, 3, 4, 4, 5, 6] : _ → ℕ) i = 3 →
      i = 4 ∨ i = 5 ∨ i = 6 := by decide
  -- The two others are complements of each other, and they are not isomorphic.
  rcases cases i (by rw [← edge_numbers, three]) with rfl | rfl | rfl
  · rw [complements 4 (by decide)] at e
    exact absurd (only_graph e) (by decide)
  · rfl
  · rw [complements 6 (by decide)] at e
    exact absurd (only_graph e) (by decide)

/-- `x.comb.walks.four-points.solution`. Every graph with four vertices is isomorphic to exactly one
of the eleven graphs of the list; `1, 1, 2, 3, 2, 1, 1` of them have `0, 1, 2, 3, 4, 5, 6` edges; and
exactly one, the path, is isomorphic to its complement. -/
theorem four_points :
    (∀ (V : Type*) [Fintype V], Fintype.card V = 4 → ∀ G : SimpleGraph V,
      ∃! i, Nonempty (G ≃g graph i)) ∧
    (∀ m : Fin 7, #{i | #(graph i).edgeFinset = m} = (![1, 1, 2, 3, 2, 1, 1] : _ → ℕ) m) ∧
    (∀ i, Nonempty (graph i ≃g (graph i)ᶜ) ↔ i = 5) ∧ graph 5 = pathGraph 4 := by
  refine ⟨fun V _ card G => ?_, ?_, fun i => ⟨fun ⟨e⟩ => only_path e, ?_⟩, ?_⟩
  · -- The names of the vertices do not matter.
    let s : V ≃ Fin 4 := Fintype.equivFinOfCardEq card
    let t : G ≃g G.map s.toEmbedding := Iso.map s G
    obtain ⟨i, ⟨e⟩⟩ := some_graph (G.map s.toEmbedding)
    exact ⟨i, ⟨t.trans e⟩, fun j ⟨f⟩ => only_graph (f.symm.trans (t.trans e))⟩
  · simp only [edge_numbers]
    decide
  · rintro rfl
    exact path_complement
  · have h : ∀ x y : Fin 4, (graph 5).Adj x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val := by decide
    ext x y
    rw [h, pathGraph_adj]

end Arche.Lessons.First.W9Graphs.FourPoints
