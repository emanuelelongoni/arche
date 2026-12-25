import Arche.Developments.SameGraph.Claim1
import Arche.Lessons.First.W9Graphs.Bijective
import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

open Finset SimpleGraph
open Arche.Lessons.First.W9Graphs
open Arche.Developments.SameGraph.Claim1

namespace Arche.Drills.Items.SameGraph

/-!
Certificates for the drills of `library/drills/dev.comb.graphs.maps.same-graph.yaml`.

Graphs are Mathlib's `SimpleGraph`: an edge joins two different vertices, and there is at most one for
each pair. `Gᶜ` is the complement, `G →g H` a homomorphism, `G ≃g H` an isomorphism.
-/

/-! ### Reverse all answers -/

/-- Drill `dev.comb.graphs.maps.same-graph/missing-lines`. If a graph has `8` vertices and `11` edges,
and `x` has `3` neighbours, then the complement has `17` edges and `x` has `4` neighbours in it. There
are `28` pairs of vertices; the edges of the graph and of its complement are together all of them; and
`x` is not a neighbour of itself in the complement. Such a graph exists. -/
theorem missing_lines :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
      Fintype.card V = 8 → #G.edgeFinset = 11 → G.degree x = 3 →
      (#Gᶜ.edgeFinset = 17 ∧ Gᶜ.degree x = 4) ∧
      #G.edgeFinset + #Gᶜ.edgeFinset = Nat.choose 8 2 ∧ ¬ Gᶜ.Adj x x) ∧
    (Nat.choose 8 2 = 28 ∧ 28 - 11 = 17 ∧ 7 - 3 = 4) ∧
    (∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj), #G.edgeFinset = 11 ∧ G.degree 0 = 3) := by
  refine ⟨fun V _ _ G _ x hV hG hx => ?_, by decide, ?_⟩
  · have all := SelfComplementary.edges_add_edges G
    rw [hV] at all
    refine ⟨⟨?_, by rw [degree_compl, hV, hx]⟩, all, Gᶜ.irrefl⟩
    rw [hG, show Nat.choose 8 2 = 28 by decide] at all
    omega
  · -- the closed line through all eight vertices, and three more edges
    refine ⟨fromRel fun x y : Fin 8 => y = x + 1 ∨ (x, y) ∈ [((0 : Fin 8), (4 : Fin 8)), (1, 5), (2, 6)],
      inferInstance, ?_, ?_⟩ <;> decide +kernel

/-! ### Does it respect both answers? -/

/-- The path with the edges `12, 23, 34`; the vertices `1, 2, 3, 4` are `0, 1, 2, 3` here. -/
abbrev path : SimpleGraph (Fin 4) := FourPoints.graph 5

/-- The map with the given four images is an isomorphism from the path to the graph of its missing
lines. -/
def IsAnswer (f : Fin 4 → Fin 4) : Prop :=
  Function.Bijective f ∧ ∀ x y, path.Adj x y ↔ pathᶜ.Adj (f x) (f y)

/-- Drill `dev.comb.graphs.maps.same-graph/path-to-missing-lines`. The path has the edges `12, 23, 34`
and its complement `13, 24, 14`. Only the third option is an isomorphism, although all four are
bijective. It sends `12, 23, 34` to `31, 14, 42`. In the first option the edge `23` goes to `32`, in the
second `12` to `21`, in the fourth `23` to itself, and these are not missing lines. -/
theorem path_to_missing_lines :
    (path.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} ∧
      pathᶜ.edgeFinset = {s(0, 2), s(1, 3), s(0, 3)}) ∧
    (¬ IsAnswer ![0, 2, 1, 3] ∧ ¬ IsAnswer ![1, 0, 3, 2] ∧ IsAnswer ![2, 0, 3, 1] ∧
      ¬ IsAnswer ![3, 1, 2, 0]) ∧
    (Function.Bijective (![0, 2, 1, 3] : Fin 4 → Fin 4) ∧
      Function.Bijective (![1, 0, 3, 2] : Fin 4 → Fin 4) ∧
      Function.Bijective (![3, 1, 2, 0] : Fin 4 → Fin 4)) ∧
    (∃ e : path ≃g pathᶜ, e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 3 ∧ e 3 = 1) ∧
    -- the edges on which the other three fail
    (path.Adj 1 2 ∧ ¬ pathᶜ.Adj 2 1 ∧ path.Adj 0 1 ∧ ¬ pathᶜ.Adj 1 0 ∧ ¬ pathᶜ.Adj 1 2) := by
  have right : IsAnswer ![2, 0, 3, 1] := by unfold IsAnswer; decide
  refine ⟨by decide, ⟨by unfold IsAnswer; decide, by unfold IsAnswer; decide, right,
    by unfold IsAnswer; decide⟩, by decide, ?_, by decide⟩
  exact ⟨⟨Equiv.ofBijective _ right.1, fun {x y} => (right.2 x y).symm⟩, rfl, rfl, rfl, rfl⟩

/-- A bijective map that sends neighbours to neighbours has an inverse that does so too exactly if both
graphs have equally many edges. -/
theorem back_iff {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : V ≃ W)
    (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) :
    (∀ u v, H.Adj u v → G.Adj (f.symm u) (f.symm v)) ↔ #G.edgeFinset = #H.edgeFinset := by
  let F : G →g H := ⟨f, fun {x y} => hf x y⟩
  constructor
  · intro back
    exact Iso.card_edgeFinset_eq (⟨f, fun {x y} => ⟨fun h => by simpa using back _ _ h, hf x y⟩⟩ :
      G ≃g H)
  · intro e u v h
    refine ((Bijective.iso_of_card_eq F f.bijective e).2 _ _).mpr ?_
    simpa [F] using h

/-- Drill `dev.comb.graphs.maps.same-graph/seven-edges`. Yes: if a bijective map between the vertices
of two finite graphs with seven edges each sends neighbours to neighbours, so does its inverse. It
sends different edges to different edges. The same holds for any two graphs with equally many edges;
if the second graph has more, the inverse always fails to send neighbours to neighbours. -/
theorem seven_edges :
    (∀ (V W : Type*) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel H.Adj] (f : V ≃ W),
      #G.edgeFinset = 7 → #H.edgeFinset = 7 → (∀ x y, G.Adj x y → H.Adj (f x) (f y)) →
      ∀ u v, H.Adj u v → G.Adj (f.symm u) (f.symm v)) ∧
    (∀ (V W : Type*) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel H.Adj] (f : V ≃ W),
      (∀ x y, G.Adj x y → H.Adj (f x) (f y)) →
      Function.Injective (Sym2.map f) ∧
      ((∀ u v, H.Adj u v → G.Adj (f.symm u) (f.symm v)) ↔ #G.edgeFinset = #H.edgeFinset)) := by
  refine ⟨fun V W _ _ G H _ _ f hG hH hf => (back_iff G H f hf).mpr (hG.trans hH.symm),
    fun V W _ _ G H _ _ f hf => ⟨?_, back_iff G H f hf⟩⟩
  exact Bijective.edges_injective (⟨f, fun {x y} => hf x y⟩ : G →g H) f.bijective

/-! ### What does every renaming keep? -/

/-- In the drawing that puts the vertex `v` at the point `P v` and draws the edges as straight lines,
two lines without a common end cross. -/
def Crossing {V : Type*} (G : SimpleGraph V) (P : V → ℝ × ℝ) : Prop :=
  ∃ a b c d, G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    (openSegment ℝ (P a) (P b) ∩ openSegment ℝ (P c) (P d)).Nonempty

/-- Two separate edges among nine vertices, `01` and `23`. -/
def twoLines : SimpleGraph (Fin 9) := fromEdgeSet {s(0, 1), s(2, 3)}

/-- The first four vertices are the corners of a square, and the others lie above it. The two edges
are its diagonals. -/
noncomputable def crossed (v : Fin 9) : ℝ × ℝ :=
  (![0, 2, 0, 2, 0, 0, 0, 0, 0] v, ![0, 2, 2, 0, 4, 5, 6, 7, 8] v)

/-- The same, but now the two edges are opposite sides of the square. -/
noncomputable def parallel (v : Fin 9) : ℝ × ℝ :=
  (![0, 2, 0, 2, 0, 0, 0, 0, 0] v, ![0, 0, 2, 2, 4, 5, 6, 7, 8] v)

theorem crossed_crossing : Crossing twoLines crossed := by
  refine ⟨0, 1, 2, 3, by simp [twoLines], by simp [twoLines], by decide, by decide, by decide,
    by decide, (1, 1), ?_, ?_⟩ <;>
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> simp [crossed]⟩

theorem parallel_not_crossing : ¬ Crossing twoLines parallel := by
  rintro ⟨a, b, c, d, ab, cd, ac, ad, bc, bd, q, ⟨s, t, -, -, st, h1⟩, ⟨s', t', -, -, st', h2⟩⟩
  have e1 := congrArg Prod.snd h1
  have e2 := congrArg Prod.snd h2
  simp only [twoLines, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at ab cd
  obtain ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩ := ab <;>
  obtain ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩ := cd <;>
  first
  | exact absurd rfl ac
  | exact absurd rfl ad
  | (simp [parallel] at e1 e2; linarith)

/-- The drawings put different vertices at different points. -/
theorem drawings_injective : Function.Injective crossed ∧ Function.Injective parallel := by
  constructor <;> intro v w h <;>
    simp only [crossed, parallel, Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h <;>
    fin_cases v <;> fin_cases w <;> first | rfl | (exfalso; revert h1 h2; norm_num)

/-- The vertex `c` is joined with `a` and `b`, among nine vertices. -/
def corner (c a b : Fin 9) : SimpleGraph (Fin 9) := fromEdgeSet {s(c, a), s(c, b)}

instance (c a b : Fin 9) : DecidableRel (corner c a b).Adj := fun x y =>
  decidable_of_iff ((s(x, y) = s(c, a) ∨ s(x, y) = s(c, b)) ∧ x ≠ y) (by simp [corner])

/-- Drill `dev.comb.graphs.maps.same-graph/which-properties`, for graphs on nine vertices, which are
`0, ..., 8` here instead of `1, ..., 9`. Options 1 and 3 pass from a graph to every isomorphic one: some
vertex has exactly two neighbours; three vertices of which any two are neighbours. Option 0 does not:
in two isomorphic graphs the first vertex has two neighbours and only one. Option 2 does not: the same
graph has a drawing with a crossing and one without. The star and the pentagon are isomorphic. -/
theorem which_properties :
    -- option 0
    (∃ (G H : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      Nonempty (G ≃g H) ∧ G.degree 0 = 2 ∧ H.degree 0 ≠ 2) ∧
    -- option 1
    (∀ (G H : SimpleGraph (Fin 9)) [DecidableRel G.Adj] [DecidableRel H.Adj], Nonempty (G ≃g H) →
      (∃ x, G.degree x = 2) → ∃ y, H.degree y = 2) ∧
    -- option 2
    (∃ (G H : SimpleGraph (Fin 9)) (P Q : Fin 9 → ℝ × ℝ), Nonempty (G ≃g H) ∧
      Function.Injective P ∧ Function.Injective Q ∧ Crossing G P ∧ ¬ Crossing H Q) ∧
    -- option 3
    (∀ G H : SimpleGraph (Fin 9), Nonempty (G ≃g H) →
      (∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) → ∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj x z) ∧
    -- the star is the complement of the pentagon
    Nonempty (cycleGraph 5 ≃g (cycleGraph 5)ᶜ) := by
  refine ⟨⟨corner 0 1 2, corner 1 0 2, inferInstance, inferInstance, ⟨⟨Equiv.swap 0 1, ?_⟩⟩,
    by decide, by decide⟩, ?_, ?_, ?_, ⟨Pentagon.starIso⟩⟩
  · intro x y
    revert x y
    decide
  · rintro G H _ _ ⟨e⟩ ⟨x, hx⟩
    exact ⟨e x, by rw [e.degree_eq, hx]⟩
  · exact ⟨twoLines, twoLines, crossed, parallel, ⟨Iso.refl⟩, drawings_injective.1,
      drawings_injective.2, crossed_crossing, parallel_not_crossing⟩
  · rintro G H ⟨e⟩ ⟨x, y, z, h1, h2, h3⟩
    exact ⟨e x, e y, e z, e.map_adj_iff.mpr h1, e.map_adj_iff.mpr h2, e.map_adj_iff.mpr h3⟩

/-- The numbers of neighbours of the five vertices, in some order. -/
def degrees (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] : Multiset ℕ :=
  univ.val.map fun v => G.degree v

/-- The list `l`, in some order, gives the numbers of neighbours in a graph with five vertices. -/
def Possible (l : Multiset ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj), degrees G = l

/-- The graph with the given edges. -/
def withEdges (l : List (Fin 5 × Fin 5)) : SimpleGraph (Fin 5) :=
  fromRel fun x y => (x, y) ∈ l

instance (l : List (Fin 5 × Fin 5)) : DecidableRel (withEdges l).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((x, y) ∈ l ∨ (y, x) ∈ l)))

/-- The sum of a possible list is twice the number of edges. -/
theorem sum_even {l : Multiset ℕ} (h : Possible l) : Even l.sum := by
  obtain ⟨G, _, rfl⟩ := h
  exact ⟨#G.edgeFinset, by rw [← two_mul]; exact G.sum_degrees_eq_twice_card_edges⟩

/-- If two vertices are joined to all others, every other vertex has at least two neighbours. -/
theorem two_of_four (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] {a b c : Fin 5} (ab : a ≠ b)
    (ca : c ≠ a) (cb : c ≠ b) (ha : G.degree a = 4) (hb : G.degree b = 4) : 2 ≤ G.degree c := by
  have all {v : Fin 5} (hv : G.degree v = 4) (cv : c ≠ v) : G.Adj c v := by
    have eq : G.neighborFinset v = univ.erase v := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simpa using ((G.mem_neighborFinset v x).mp hx).ne'
      · rw [card_erase_of_mem (mem_univ v), card_univ, card_neighborFinset_eq_degree, hv,
          Fintype.card_fin]
    exact ((G.mem_neighborFinset v c).mp (by rw [eq]; simpa using cv)).symm
  rw [← card_neighborFinset_eq_degree, ← card_pair ab]
  refine card_le_card fun x hx => ?_
  rw [mem_neighborFinset]
  rcases mem_insert.mp hx with rfl | hx
  · exact all ha ca
  · rw [mem_singleton.mp hx]; exact all hb cb

/-- Drill `dev.comb.graphs.maps.same-graph/possible-degrees`. The lists `3, 3, 3, 3, 2` and
`2, 2, 2, 1, 1` are possible, the lists `3, 3, 3, 2, 2` and `4, 4, 2, 1, 1` are not. The sum of the
numbers is always even, and the second list has the sum `13`. If two vertices have four neighbours,
every other has at least two. A path, and a triangle with a separate edge, give `2, 2, 2, 1, 1`; all ten
edges without `ab`, `bc` and `de` give `3, 3, 3, 3, 2`. -/
theorem possible_degrees :
    (Possible {3, 3, 3, 3, 2} ∧ ¬ Possible {3, 3, 3, 2, 2} ∧ ¬ Possible {4, 4, 2, 1, 1} ∧
      Possible {2, 2, 2, 1, 1}) ∧
    ((∀ l, Possible l → Even l.sum) ∧ 3 + 3 + 3 + 2 + 2 = 13 ∧ Even (4 + 4 + 2 + 1 + 1)) ∧
    (∀ (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] (a b c : Fin 5), a ≠ b → c ≠ a → c ≠ b →
      G.degree a = 4 → G.degree b = 4 → 2 ≤ G.degree c) ∧
    -- a path, a triangle with a separate edge, and the ten edges without three
    degrees (withEdges [(0, 1), (1, 2), (2, 3), (3, 4)]) = {2, 2, 2, 1, 1} ∧
    degrees (withEdges [(0, 1), (1, 2), (0, 2), (3, 4)]) = {2, 2, 2, 1, 1} ∧
    degrees (withEdges [(0, 1), (1, 2), (3, 4)])ᶜ = {3, 3, 3, 3, 2} := by
  have p : degrees (withEdges [(0, 1), (1, 2), (2, 3), (3, 4)]) = {2, 2, 2, 1, 1} := by decide
  have q : degrees (withEdges [(0, 1), (1, 2), (3, 4)])ᶜ = {3, 3, 3, 3, 2} := by decide
  refine ⟨⟨⟨_, _, q⟩, fun h => ?_, ?_, ⟨_, _, p⟩⟩, ⟨fun l => sum_even, by decide, by decide⟩,
    fun G _ a b c ab ca cb => two_of_four G ab ca cb, p, by decide, q⟩
  · exact absurd (sum_even h) (by decide)
  · rintro ⟨G, _, h⟩
    have count (k : ℕ) : #{v | G.degree v = k} = ({4, 4, 2, 1, 1} : Multiset ℕ).count k := by
      rw [← h, degrees, Multiset.count_map]
      simp only [eq_comm (a := k)]
      rfl
    obtain ⟨a, b, ab, e⟩ := card_eq_two.mp ((count 4).trans (by decide))
    have ha : a ∈ ({v | G.degree v = 4} : Finset (Fin 5)) := by rw [e]; simp
    have hb : b ∈ ({v | G.degree v = 4} : Finset (Fin 5)) := by rw [e]; simp
    obtain ⟨c, hc⟩ : ({v | G.degree v = 1} : Finset (Fin 5)).Nonempty :=
      card_pos.mp (by rw [count 1]; decide)
    simp only [mem_filter, mem_univ, true_and] at ha hb hc
    have := two_of_four G ab (c := c) (by rintro rfl; omega) (by rintro rfl; omega) ha hb
    omega

/-! ### Names and symmetries -/

/-- The graph whose edges are the pairs inside `S` and the pairs outside `S`. If `S` has three of the
six vertices, it consists of two triangles without a common vertex. -/
def split (S : Finset (Fin 6)) : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ (x ∈ S ↔ y ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (S : Finset (Fin 6)) : DecidableRel (split S).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x ∈ S ↔ y ∈ S)))

/-- The triangles that contain the first vertex. -/
def triangles : Finset (Finset (Fin 6)) := {S ∈ powersetCard 3 univ | 0 ∈ S}

/-- Two triangles without a common vertex, given by the one that contains the first vertex. -/
theorem split_iff (G : SimpleGraph (Fin 6)) :
    (∃ S : Finset (Fin 6), #S = 3 ∧ G = split S) ↔ ∃ S ∈ triangles, G = split S := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    by_cases h : 0 ∈ S
    · exact ⟨S, by simp [triangles, hS, h], rfl⟩
    · refine ⟨Sᶜ, by simp [triangles, card_compl, hS, h], ?_⟩
      ext x y
      simp only [split, mem_compl]
      tauto
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, by simp only [triangles, mem_filter, mem_powersetCard] at hS; exact hS.1.2, rfl⟩

/-- Different triangles through the first vertex give different graphs. -/
theorem split_injective : Set.InjOn split (triangles : Set (Finset (Fin 6))) := by
  intro S hS T hT e
  simp only [triangles, coe_filter, Set.mem_ofPred_eq] at hS hT
  ext x
  by_cases h : x = 0
  · simp [h, hS.2, hT.2]
  · have := congrArg (fun G : SimpleGraph (Fin 6) => G.Adj x 0) e
    simpa [split, h, hS.2, hT.2] using this

/-- Any two sets of three vertices are exchanged by a permutation, so the graphs are isomorphic. -/
theorem split_iso {S T : Finset (Fin 6)} (h : #S = #T) : Nonempty (split S ≃g split T) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 6), ∀ x, σ x ∈ T ↔ x ∈ S := by
    let e : {x // x ∈ S} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
    refine ⟨e.extendSubtype, fun x => ⟨fun hx => ?_, fun hx => e.extendSubtype_mem x hx⟩⟩
    by_contra no
    exact e.extendSubtype_not_mem x no hx
  exact ⟨⟨σ, fun {x y} => by simp [split, hσ]⟩⟩

/-- A graph is a copy of `split {1, 2, 3}` exactly if it consists of two triangles without a common
vertex. -/
theorem copy_iff (G : SimpleGraph (Fin 6)) :
    Nonempty (G ≃g split {0, 1, 2}) ↔ ∃ S : Finset (Fin 6), #S = 3 ∧ G = split S := by
  constructor
  · rintro ⟨e⟩
    refine ⟨({0, 1, 2} : Finset (Fin 6)).map e.symm.toEquiv.toEmbedding, by simp, ?_⟩
    ext x y
    have m (x : Fin 6) : x ∈ ({0, 1, 2} : Finset (Fin 6)).map e.symm.toEquiv.toEmbedding ↔
        e x ∈ ({0, 1, 2} : Finset (Fin 6)) := mem_map_equiv
    have inj : e x = e y ↔ x = y := e.injective.eq_iff
    rw [← e.map_adj_iff]
    exact and_congr (not_congr inj) (iff_congr (m x).symm (m y).symm)
  · rintro ⟨S, hS, rfl⟩
    exact split_iso (hS.trans (by decide))

/-- There are ten of them. -/
theorem card_two_triangles : Nat.card (Copies 6 (split {0, 1, 2})) = 10 := by
  classical
  have e : {G : SimpleGraph (Fin 6) | Nonempty (G ≃g split {0, 1, 2})} =
      ((triangles.image split : Finset _) : Set (SimpleGraph (Fin 6))) := by
    ext G
    rw [Set.mem_ofPred_eq, copy_iff, split_iff]
    simp [eq_comm]
  change Nat.card {G : SimpleGraph (Fin 6) | Nonempty (G ≃g split {0, 1, 2})} = 10
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_image_of_injOn split_injective]
  decide

/-- The hexagon has twelve symmetries. -/
theorem hexagon_symmetries : Nat.card (cycleGraph 6 ≃g cycleGraph 6) = 12 := by
  rw [Nat.card_congr (symmetries _), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- Drill `dev.comb.graphs.maps.same-graph/copies-on-six`, for the vertices `0, ..., 5` instead of
`1, ..., 6`. Ten graphs consist of two triangles without a common vertex, and sixty of one hexagon. The
ten correspond to the triangles that contain the first vertex. Two triangles have `72` symmetries and
a hexagon has `12`, and the number of copies times the number of symmetries is `720` in both cases. In
both graphs every vertex has two neighbours. -/
theorem copies_on_six :
    (Nat.card {G : SimpleGraph (Fin 6) // ∃ S : Finset (Fin 6), #S = 3 ∧
        ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x ∈ S ↔ y ∈ S)} = 10 ∧
      Nat.card {G : SimpleGraph (Fin 6) // Nonempty (G ≃g cycleGraph 6)} = 60) ∧
    (#triangles = Nat.choose 5 2 ∧ Nat.choose 5 2 = 10) ∧
    (Nat.card (split {0, 1, 2} ≃g split {0, 1, 2}) = 72 ∧
      Nat.card (cycleGraph 6 ≃g cycleGraph 6) = 12) ∧
    (Nat.factorial 6 = 720 ∧ Nat.factorial 3 * Nat.factorial 3 * 2 = 72 ∧ 6 * 2 = 12 ∧
      720 / 72 = 10 ∧ 720 / 12 = 60) ∧
    ((∀ x, (split {0, 1, 2}).degree x = 2) ∧ ∀ x, (cycleGraph 6).degree x = 2) := by
  have h1 := copies_mul_symmetries (n := 6) (by simp) (split {0, 1, 2})
  have h2 := copies_mul_symmetries (n := 6) (by simp) (cycleGraph 6)
  have f : Nat.factorial 6 = 720 := rfl
  rw [card_two_triangles, f] at h1
  rw [hexagon_symmetries, f] at h2
  refine ⟨⟨?_, by unfold Copies at h2; omega⟩, by decide, ⟨by omega, hexagon_symmetries⟩, by decide,
    by decide⟩
  rw [← card_two_triangles]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun G => ?_)
  rw [copy_iff]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  constructor
  · intro h
    ext x y
    exact h x y
  · rintro rfl x y
    exact Iff.rfl

end Arche.Drills.Items.SameGraph
