import Arche.Lessons.Graphs.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic

set_option autoImplicit false

open SimpleGraph

namespace Arche.Drills.Items.HowFewColours

/-!
Certificates for the drills of
`library/drills/dev.comb.graphs.colouring.how-few-colours.yaml`.

A graph is a `SimpleGraph`: no loops and no double lines. `G.Colorable k` says that the vertices can
be coloured with `k` colours such that neighbours have different colours, and `G.chromaticNumber` is
the least such `k`. The points `1, …, n` of a ring are `0, …, n - 1` here.
-/

/-- Two colours are not enough if three vertices are neighbours of each other. -/
theorem not_two_of_triangle {V : Type*} {G : SimpleGraph V} {x y z : V} (h1 : G.Adj x y)
    (h2 : G.Adj y z) (h3 : G.Adj x z) : ¬ G.Colorable 2 := by
  rintro ⟨c⟩
  have := c.valid h1
  have := c.valid h2
  have := c.valid h3
  omega

/-- Three vertices of which any two are neighbours form a clique. -/
theorem clique_of_three {V : Type*} {G : SimpleGraph V} {x y z : V} (h1 : G.Adj x y)
    (h2 : G.Adj y z) (h3 : G.Adj x z) : G.IsClique {x, y, z} := by
  simp [h1, h2, h3]

/-! ### Are two colours enough? -/

/-- The corners and edges of a cube. A corner has three coordinates, each `0` or `1`, and an edge
changes exactly one of them. -/
def cube : SimpleGraph (Fin 2 × Fin 2 × Fin 2) where
  Adj x y := (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 = y.2.2) ∨
    (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Drill `dev.comb.graphs.colouring.how-few-colours/which-with-two`. Two colours are enough for the
cube and for the hexagon with the line `14`, and not for the hexagon with the line `13` or for the ring
of seven with the line `13`. On the cube the parity of the sum of the coordinates is a colouring. In
every colouring of the hexagon with two colours, opposite corners have different colours. In the last
two graphs `1, 2, 3` are neighbours of each other, and the ring of seven alone needs more than two. -/
theorem which_with_two :
    (cube.Colorable 2 ∧ (cycleGraph 6 ⊔ edge 0 3).Colorable 2 ∧
      ¬ (cycleGraph 6 ⊔ edge 0 2).Colorable 2 ∧ ¬ (cycleGraph 7 ⊔ edge 0 2).Colorable 2) ∧
    (∀ x y, cube.Adj x y →
      (x.1.val + x.2.1.val + x.2.2.val) % 2 ≠ (y.1.val + y.2.1.val + y.2.2.val) % 2) ∧
    (∀ c : (cycleGraph 6).Coloring (Fin 2), ∀ i, c i ≠ c (i + 3)) ∧
    ((cycleGraph 6 ⊔ edge 0 2).IsClique {0, 1, 2} ∧ (cycleGraph 7 ⊔ edge 0 2).IsClique {0, 1, 2}) ∧
    ¬ (cycleGraph 7).Colorable 2 := by
  have parity : ∀ x y, cube.Adj x y →
      (x.1.val + x.2.1.val + x.2.2.val) % 2 ≠ (y.1.val + y.2.1.val + y.2.2.val) % 2 := by
    unfold cube; decide
  have hex : ∀ x y : Fin 6, (cycleGraph 6 ⊔ edge 0 3).Adj x y →
      (⟨x.val % 2, by omega⟩ : Fin 2) ≠ ⟨y.val % 2, by omega⟩ := by
    simp only [sup_adj, edge_adj]; decide
  have t6 : (cycleGraph 6 ⊔ edge 0 2).Adj 0 1 ∧ (cycleGraph 6 ⊔ edge 0 2).Adj 1 2 ∧
      (cycleGraph 6 ⊔ edge 0 2).Adj 0 2 := by simp only [sup_adj, edge_adj]; decide
  have t7 : (cycleGraph 7 ⊔ edge 0 2).Adj 0 1 ∧ (cycleGraph 7 ⊔ edge 0 2).Adj 1 2 ∧
      (cycleGraph 7 ⊔ edge 0 2).Adj 0 2 := by simp only [sup_adj, edge_adj]; decide
  refine ⟨⟨⟨Coloring.mk (fun x => ⟨(x.1.val + x.2.1.val + x.2.2.val) % 2, by omega⟩)
      fun {x y} a e => parity x y a (congrArg Fin.val e)⟩, ⟨Coloring.mk _ fun {x y} => hex x y⟩,
      not_two_of_triangle t6.1 t6.2.1 t6.2.2, not_two_of_triangle t7.1 t7.2.1 t7.2.2⟩, parity,
    fun c i => ?_, ⟨clique_of_three t6.1 t6.2.1 t6.2.2,
      clique_of_three t7.1 t7.2.1 t7.2.2⟩, fun h => ?_⟩
  · have step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) ∧ (cycleGraph 6).Adj (i + 1) (i + 2) ∧
        (cycleGraph 6).Adj (i + 2) (i + 3) := by decide
    have h1 := c.valid (step i).1
    have h2 := c.valid (step i).2.1
    have h3 := c.valid (step i).2.2
    omega
  · have := h.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd 7 (by omega) (by decide)] at this
    exact absurd this (by decide)

/-- No cycle of the graph has odd length. -/
def NoOddCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.IsCycle → ¬ Odd p.length

/-- Given one colouring `c₀` with two colours, any other one is given by the set of components on
which it differs from `c₀`. -/
def coloringEquiv {V : Type*} {G : SimpleGraph V} (c₀ : G.Coloring Bool) :
    G.Coloring Bool ≃ (G.ConnectedComponent → Bool) where
  toFun c := ConnectedComponent.lift (fun v => xor (c v) (c₀ v)) fun v w p _ => by
    have h1 := c.even_length_iff_congr p
    have h2 := c₀.even_length_iff_congr p
    revert h1 h2
    cases c v <;> cases c w <;> cases c₀ v <;> cases c₀ w <;> simp
  invFun f := Coloring.mk (fun v => xor (f (G.connectedComponentMk v)) (c₀ v)) fun {v w} a => by
    have h := c₀.valid a
    rw [ConnectedComponent.sound a.reachable]
    revert h
    cases f (G.connectedComponentMk w) <;> cases c₀ v <;> cases c₀ w <;> simp
  left_inv c := by
    apply DFunLike.ext
    intro v
    change xor (xor (c v) (c₀ v)) (c₀ v) = c v
    simp
  right_inv f := by
    funext k
    induction k using ConnectedComponent.ind with | _ v =>
    change xor (xor (f (G.connectedComponentMk v)) (c₀ v)) (c₀ v) = _
    simp

/-- A graph with finitely many vertices and without odd cycles has `2 ^ k` colourings with two colours,
where `k` is the number of its components. -/
theorem card_colorings {V : Type*} [Finite V] {G : SimpleGraph V} (h : NoOddCycle G) :
    Nat.card (G.Coloring (Fin 2)) = 2 ^ Nat.card G.ConnectedComponent := by
  obtain ⟨c, hc⟩ := Arche.Lessons.Graphs.Bipartite.coloring.mpr
    fun x p hp => Nat.not_odd_iff_even.mp (h x p hp)
  have : Finite G.ConnectedComponent := Quot.finite _
  rw [Nat.card_congr ((G.recolorOfEquiv finTwoEquiv).trans
    (coloringEquiv (Coloring.mk c fun {x y} => hc x y))), Nat.card_fun]
  simp

/-- A graph that has a colouring with two colours has no odd cycle. -/
theorem noOddCycle {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) : NoOddCycle G :=
  fun _ p _ => Nat.not_odd_iff_even.mpr ((c.even_length_iff_congr p).mpr Iff.rfl)

/-- Ten vertices in three components: `0` is joined to `3, …, 9`, and `1` and `2` have no neighbour. -/
def three : SimpleGraph (Fin 10) where
  Adj x y := (x = 0 ∧ 3 ≤ y) ∨ (y = 0 ∧ 3 ≤ x)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem three_components : Nat.card three.ConnectedComponent = 3 := by
  -- the component of a vertex: that of `1`, that of `2`, or the large one
  let f : Fin 10 → Fin 3 := fun x => if x = 1 then 1 else if x = 2 then 2 else 0
  have const : ∀ x y, three.Adj x y → f x = f y := by unfold three; decide
  have walk {x y : Fin 10} (p : three.Walk x y) : f x = f y := by
    induction p with
    | nil => rfl
    | cons a _ ih => exact (const _ _ a).trans ih
  have near : ∀ x : Fin 10, f x = 0 → x = 0 ∨ three.Adj x 0 := by unfold three; decide
  have reach0 (x : Fin 10) (h : f x = 0) : three.Reachable x 0 := by
    rcases near x h with rfl | a
    exacts [Reachable.refl _, a.reachable]
  have alone : ∀ x y : Fin 10, f x = f y → x = y ∨ (f x = 0 ∧ f y = 0) := by decide
  let g : three.ConnectedComponent → Fin 3 := ConnectedComponent.lift f fun _ _ p _ => walk p
  have bij : Function.Bijective g := by
    constructor
    · intro a b
      induction a using ConnectedComponent.ind with | _ x =>
      induction b using ConnectedComponent.ind with | _ y =>
      intro e
      rcases alone x y e with rfl | ⟨hx, hy⟩
      · rfl
      · exact ConnectedComponent.sound ((reach0 x hx).trans (reach0 y hy).symm)
    · intro i
      have : ∀ i : Fin 3, ∃ x, f x = i := by decide
      obtain ⟨x, hx⟩ := this i
      exact ⟨three.connectedComponentMk x, hx⟩
  rw [Nat.card_congr (Equiv.ofBijective g bij)]
  simp

/-- Drill `dev.comb.graphs.colouring.how-few-colours/how-many-with-two`. A graph with ten vertices and
without odd cycles has `2` colourings with two colours if it is connected, and `8 = 2 · 2 · 2` if it has
three components; there are such graphs of both kinds. In a connected graph, for each colour of one
vertex there is exactly one colouring. In general there are `2 ^ k`, for `k` components. -/
theorem how_many_with_two :
    (∀ (V : Type*) (G : SimpleGraph V), Nat.card V = 10 → NoOddCycle G → G.Connected →
      Nat.card (G.Coloring (Fin 2)) = 2 ∧
      ∀ (v : V) (i : Fin 2), ∃! c : G.Coloring (Fin 2), c v = i) ∧
    (∀ (V : Type*) (G : SimpleGraph V), Nat.card V = 10 → NoOddCycle G →
      Nat.card G.ConnectedComponent = 3 → Nat.card (G.Coloring (Fin 2)) = 8) ∧
    (∀ (V : Type*) [Finite V] (G : SimpleGraph V), NoOddCycle G →
      Nat.card (G.Coloring (Fin 2)) = 2 ^ Nat.card G.ConnectedComponent) ∧
    (∃ G : SimpleGraph (Fin 10), NoOddCycle G ∧ G.Connected) ∧
    (∃ G : SimpleGraph (Fin 10), NoOddCycle G ∧ Nat.card G.ConnectedComponent = 3) ∧
    2 * 2 * 2 = 8 := by
  refine ⟨fun V G hV h con => ?_, fun V G hV h k => ?_, fun V _ G h => card_colorings h,
    ⟨pathGraph 10, noOddCycle (pathGraph.bicoloring 10), connected_pathGraph_add_one 9⟩,
    ⟨three, noOddCycle (Coloring.mk (fun x => decide (x = 0)) ?_), three_components⟩, by norm_num⟩
  · have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have one : Nat.card G.ConnectedComponent = 1 :=
      Nat.card_eq_one_iff_unique.mpr
        ⟨con.preconnected.subsingleton_connectedComponent, ⟨G.connectedComponentMk con.nonempty.some⟩⟩
    have two := card_colorings h
    rw [one, pow_one] at two
    refine ⟨two, fun v i => ?_⟩
    -- two colourings that agree in `v` agree along every walk
    have unique (c d : G.Coloring (Fin 2)) (e : c v = d v) : c = d := by
      apply DFunLike.ext
      intro w
      obtain ⟨p⟩ := con.preconnected v w
      induction p with
      | nil => exact e
      | cons a _ ih =>
        refine ih ?_
        have := c.valid a
        have := d.valid a
        omega
    have : Nonempty (G.Coloring (Fin 2)) := (Nat.card_pos_iff.mp (by omega)).1
    obtain ⟨c⟩ := this
    by_cases hc : c v = i
    · exact ⟨c, hc, fun d hd => unique d c (hd.trans hc.symm)⟩
    · let d : G.Coloring (Fin 2) := G.recolorOfEquiv (Equiv.swap 0 1) c
      have hd : d v = i := by
        have sw : ∀ a i : Fin 2, a ≠ i → Equiv.swap 0 1 a = i := by decide
        exact sw _ _ hc
      exact ⟨d, hd, fun b hb => unique b d (hb.trans hd.symm)⟩
  · have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    rw [card_colorings h, k]
    norm_num
  · intro v w
    revert v w
    unfold three
    decide

/-! ### Colourings as maps -/

/-- A finite graph with a vertex and a homomorphism to the ring with five points takes over a colouring
with three colours, so it needs one, two or three. -/
theorem pentagon_bound {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (h : Nonempty (G →g cycleGraph 5)) :
    ∃ k : ℕ, G.chromaticNumber = k ∧ (k = 1 ∨ k = 2 ∨ k = 3) := by
  obtain ⟨f⟩ := h
  have le : G.chromaticNumber ≤ (3 : ℕ) := (chromaticNumber_mono_of_hom f).trans_eq
    (chromaticNumber_cycleGraph_of_odd 5 (by omega) (by decide))
  have ne : G.chromaticNumber ≠ 0 := by
    rw [Ne, chromaticNumber_eq_zero_iff]
    exact not_isEmpty_of_nonempty V
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 3) le)
  rw [← hk] at le ne ⊢
  have := Nat.cast_le.mp le
  have : k ≠ 0 := fun h => ne (by rw [h]; rfl)
  exact ⟨k, rfl, by omega⟩

/-- Drill `dev.comb.graphs.colouring.how-few-colours/mapped-to-a-pentagon`. The least numbers of
colours of the finite graphs with at least one vertex that have a homomorphism to the ring with five
points are exactly `1`, `2` and `3`, so not `4`. The number `1` occurs for a single point, `2` for two
points with a line, and `3` for the ring itself. -/
theorem mapped_to_a_pentagon :
    (∀ (V : Type*) [Finite V] [Nonempty V] (G : SimpleGraph V), Nonempty (G →g cycleGraph 5) →
      G.chromaticNumber = 1 ∨ G.chromaticNumber = 2 ∨ G.chromaticNumber = 3) ∧
    (∀ k : ℕ, (∃ (V : Type) (_ : Finite V) (_ : Nonempty V) (G : SimpleGraph V),
      Nonempty (G →g cycleGraph 5) ∧ G.chromaticNumber = k) ↔ k = 1 ∨ k = 2 ∨ k = 3) ∧
    ((⊥ : SimpleGraph (Fin 1)).chromaticNumber = 1 ∧
      (⊤ : SimpleGraph (Fin 2)).chromaticNumber = 2 ∧ (cycleGraph 5).chromaticNumber = 3) := by
  have ring : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by omega) (by decide)
  have one : (⊥ : SimpleGraph (Fin 1)).chromaticNumber = 1 := chromaticNumber_bot
  have two : (⊤ : SimpleGraph (Fin 2)).chromaticNumber = 2 := by simp [chromaticNumber_top]
  refine ⟨fun V _ _ G h => ?_, fun k => ⟨?_, ?_⟩, one, two, ring⟩
  · obtain ⟨k, hk, rfl | rfl | rfl⟩ := pentagon_bound G h
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
  · rintro ⟨V, _, _, G, h, e⟩
    obtain ⟨j, hj, hk⟩ := pentagon_bound G h
    rw [e] at hj
    rwa [Nat.cast_inj.mp hj]
  · rintro (rfl | rfl | rfl)
    · exact ⟨Fin 1, inferInstance, inferInstance, ⊥, ⟨⟨fun _ => 0, fun h => h.elim⟩⟩, one⟩
    · refine ⟨Fin 2, inferInstance, inferInstance, ⊤, ⟨⟨fun i => ⟨i.val, by omega⟩, ?_⟩⟩, two⟩
      intro a b
      revert a b
      decide
    · exact ⟨Fin 5, inferInstance, inferInstance, cycleGraph 5, ⟨Hom.id⟩, ring⟩

/-- Homomorphisms, written as maps with a property. -/
def homEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G →g H) ≃ {f : V → W // ∀ x y, G.Adj x y → H.Adj (f x) (f y)} where
  toFun f := ⟨f, fun _ _ => f.map_adj⟩
  invFun f := ⟨f.1, fun {x y} => f.2 x y⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Drill `dev.comb.graphs.colouring.how-few-colours/count-the-maps`. There are `24 = 3 · 2 · 2 · 2`
homomorphisms from the path with four vertices to the triangle, and `6 = 3!` from the triangle to
itself. They are the maps to three colours that give neighbours different colours. Those from the
triangle are injective, and none of those from the path is. -/
theorem count_the_maps :
    (Nat.card (pathGraph 4 →g (⊤ : SimpleGraph (Fin 3))) = 24 ∧
      Nat.card ((⊤ : SimpleGraph (Fin 3)) →g (⊤ : SimpleGraph (Fin 3))) = 6) ∧
    (∀ (V : Type*) (G : SimpleGraph V) (f : V → Fin 3),
      (∀ x y, G.Adj x y → (⊤ : SimpleGraph (Fin 3)).Adj (f x) (f y)) ↔
        ∀ x y, G.Adj x y → f x ≠ f y) ∧
    (∀ f : (⊤ : SimpleGraph (Fin 3)) →g (⊤ : SimpleGraph (Fin 3)), Function.Injective f) ∧
    (∀ f : pathGraph 4 →g (⊤ : SimpleGraph (Fin 3)), ¬ Function.Injective f) ∧
    (3 * 2 * 2 * 2 = 24 ∧ Nat.factorial 3 = 6) := by
  refine ⟨⟨?_, ?_⟩, fun V G f => by simp, fun f x y e => ?_, fun f h => ?_, by norm_num, by decide⟩
  · rw [Nat.card_congr (homEquiv _ _)]
    simp only [pathGraph_adj, top_adj]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · rw [Nat.card_congr (homEquiv _ _)]
    simp only [top_adj]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · by_contra ne
    exact (f.map_adj ((top_adj x y).mpr ne)).ne e
  · simpa using Fintype.card_le_of_injective f h

/-! ### How many are needed? -/

/-- A cell of the Sudoku: its row and its column, counted from `0`. -/
abbrev Cell := Fin 9 × Fin 9

/-- The block of a cell: which three rows, and which three columns. -/
def block (x : Cell) : ℕ × ℕ := (x.1.val / 3, x.2.val / 3)

/-- Two different cells are joined if they lie in the same row, column or block. -/
def sudokuGraph : SimpleGraph Cell where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨ block x = block y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (Or.imp Eq.symm Eq.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel sudokuGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨ block x = block y)))

/-- A finished Sudoku: the same digit never stands twice in a row, in a column, or in a block. The
digits `1, …, 9` are `0, …, 8` here. -/
def Finished (s : Cell → Fin 9) : Prop :=
  (∀ r, Set.InjOn s {x | x.1 = r}) ∧ (∀ k, Set.InjOn s {x | x.2 = k}) ∧
    ∀ b, Set.InjOn s {x | block x = b}

/-- One finished Sudoku, with every digit made smaller by `1`. -/
def example1 (x : Cell) : Fin 9 :=
  (![![0, 1, 2, 3, 4, 5, 6, 7, 8],
     ![3, 4, 5, 6, 7, 8, 0, 1, 2],
     ![6, 7, 8, 0, 1, 2, 3, 4, 5],
     ![1, 2, 3, 4, 5, 6, 7, 8, 0],
     ![4, 5, 6, 7, 8, 0, 1, 2, 3],
     ![7, 8, 0, 1, 2, 3, 4, 5, 6],
     ![2, 3, 4, 5, 6, 7, 8, 0, 1],
     ![5, 6, 7, 8, 0, 1, 2, 3, 4],
     ![8, 0, 1, 2, 3, 4, 5, 6, 7]] : Fin 9 → Fin 9 → Fin 9) x.1 x.2

theorem finished_iff (s : Cell → Fin 9) :
    Finished s ↔ ∀ x y, sudokuGraph.Adj x y → s x ≠ s y := by
  constructor
  · rintro ⟨h1, h2, h3⟩ x y ⟨ne, h | h | h⟩ e
    · exact ne (h1 y.1 h rfl e)
    · exact ne (h2 y.2 h rfl e)
    · exact ne (h3 (block y) h rfl e)
  · intro h
    refine ⟨fun r x hx y hy e => ?_, fun k x hx y hy e => ?_, fun b x hx y hy e => ?_⟩ <;>
      by_contra ne
    · exact h x y ⟨ne, Or.inl (hx.trans hy.symm)⟩ e
    · exact h x y ⟨ne, Or.inr (Or.inl (hx.trans hy.symm))⟩ e
    · exact h x y ⟨ne, Or.inr (Or.inr (hx.trans hy.symm))⟩ e

/-- Drill `dev.comb.graphs.colouring.how-few-colours/sudoku`. In the graph of the Sudoku each cell has
`20` neighbours: `8` in its row, `8` in its column, and `4` more in its block. The least number of
colours is `9`: the nine cells of a row are neighbours of each other, and there is a finished Sudoku.
The finished Sudokus are exactly the colourings with nine colours. -/
theorem sudoku :
    ((∀ x, sudokuGraph.degree x = 20) ∧ sudokuGraph.chromaticNumber = 9) ∧
    (∀ x : Cell, (Finset.univ.filter fun y => y ≠ x ∧ y.1 = x.1).card = 8 ∧
      (Finset.univ.filter fun y => y ≠ x ∧ y.2 = x.2).card = 8 ∧
      (Finset.univ.filter fun y => block y = block x ∧ y.1 ≠ x.1 ∧ y.2 ≠ x.2).card = 4) ∧
    (∀ r : Fin 9, (sudokuGraph.IsClique {x | x.1 = r}) ∧
      (Finset.univ.filter fun x : Cell => x.1 = r).card = 9) ∧
    (∀ s : Cell → Fin 9, Finished s ↔ ∀ x y, sudokuGraph.Adj x y → s x ≠ s y) ∧
    Finished example1 := by
  have ex : ∀ x y, sudokuGraph.Adj x y → example1 x ≠ example1 y := by decide +kernel
  have clique (r : Fin 9) : sudokuGraph.IsClique {x | x.1 = r} :=
    fun x hx y hy ne => ⟨ne, Or.inl (hx.trans hy.symm)⟩
  have nine : ∀ r : Fin 9, (Finset.univ.filter fun x : Cell => x.1 = r).card = 9 := by
    decide +kernel
  refine ⟨⟨by decide +kernel, le_antisymm ?_ ?_⟩, by decide +kernel, fun r => ⟨clique r, nine r⟩,
    finished_iff, (finished_iff _).mpr ex⟩
  · exact chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk example1 fun {x y} => ex x y⟩
  · have := IsClique.card_le_chromaticNumber (G := sudokuGraph)
      (s := Finset.univ.filter fun x : Cell => x.1 = 0) (by simpa using clique 0)
    rw [nine 0] at this
    exact this

/-- Drill `dev.comb.graphs.colouring.how-few-colours/many-neighbours`. It is false that every graph in
which each vertex has exactly `100` neighbours needs at least three colours. For `100` left and `100`
right points, with each left one joined to each right one, every point has `100` neighbours, and the
least number of colours is two. -/
theorem many_neighbours :
    (¬ ∀ (V : Type) (G : SimpleGraph V), (∀ v, (G.neighborSet v).ncard = 100) →
      3 ≤ G.chromaticNumber) ∧
    (∀ v, ((completeBipartiteGraph (Fin 100) (Fin 100)).neighborSet v).ncard = 100) ∧
    (completeBipartiteGraph (Fin 100) (Fin 100)).chromaticNumber = 2 := by
  have deg : ∀ v, ((completeBipartiteGraph (Fin 100) (Fin 100)).neighborSet v).ncard = 100 := by
    rintro (v | v)
    · have : (completeBipartiteGraph (Fin 100) (Fin 100)).neighborSet (Sum.inl v) =
          Set.range Sum.inr := by ext (w | w) <;> simp
      rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective]
      simp
    · have : (completeBipartiteGraph (Fin 100) (Fin 100)).neighborSet (Sum.inr v) =
          Set.range Sum.inl := by ext (w | w) <;> simp
      rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective]
      simp
  have two : (completeBipartiteGraph (Fin 100) (Fin 100)).chromaticNumber = 2 :=
    CompleteBipartiteGraph.chromaticNumber
  refine ⟨fun h => ?_, deg, two⟩
  have := h _ _ deg
  rw [two] at this
  exact absurd this (by decide)

/-- Among any four guests there are two who do not like each other. -/
def FourQuarrel {V : Type*} (dislike : SimpleGraph V) : Prop :=
  ∀ s : Finset V, s.card = 4 → ∃ x ∈ s, ∃ y ∈ s, dislike.Adj x y

/-- Seven groups, six of them with three guests and one with two. Guests of different groups do not
like each other. -/
def groups : SimpleGraph (Fin 20) where
  Adj x y := x.val / 3 ≠ y.val / 3
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Drill `dev.comb.graphs.colouring.how-few-colours/few-places`. Let `20` guests be given such that
among any four there are two who do not like each other, and seat them such that no two of these are at
the same table. Then at most `3` sit at any table, and at least `7` tables are used. Neither number can
be improved: for some `20` guests of this kind there is a seating with exactly seven tables, and three
guests at one of them. -/
theorem few_places :
    (∀ (V T : Type*) (dislike : SimpleGraph V) (table : V → T), Nat.card V = 20 →
      FourQuarrel dislike → (∀ x y, dislike.Adj x y → table x ≠ table y) →
      (∀ t, {x | table x = t}.ncard ≤ 3) ∧ 7 ≤ (Set.range table).ncard) ∧
    (∃ (dislike : SimpleGraph (Fin 20)) (table : Fin 20 → Fin 7), FourQuarrel dislike ∧
      (∀ x y, dislike.Adj x y → table x ≠ table y) ∧
      (∃ t, {x | table x = t}.ncard = 3) ∧ (Set.range table).ncard = 7) ∧
    6 * 3 = 18 ∧ 18 < 20 := by
  classical
  refine ⟨fun V T dislike table hV four proper => ?_, ?_, by norm_num, by norm_num⟩
  · have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite V
    have atMost (t : T) : (Finset.univ.filter fun x => table x = t).card ≤ 3 := by
      by_contra big
      obtain ⟨s, hs, card⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_le big)
      obtain ⟨x, hx, y, hy, a⟩ := four s card
      exact proper x y a ((Finset.mem_filter.mp (hs hx)).2.trans (Finset.mem_filter.mp (hs hy)).2.symm)
    constructor
    · intro t
      rw [Set.ncard_eq_toFinset_card']
      simpa using atMost t
    · have count := Finset.card_le_mul_card_image (f := table) Finset.univ 3 fun t _ => atMost t
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hV] at count
      have : (Set.range table).ncard = (Finset.univ.image table).card := by
        rw [← Set.ncard_coe_finset]
        simp
      omega
  · refine ⟨groups, fun x => ⟨x.val / 3, by omega⟩, fun s hs => ?_, fun x y a e => ?_, ⟨0, ?_⟩, ?_⟩
    · by_contra no
      push Not at no
      obtain ⟨z, hz⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      have small : s.image Fin.val ⊆ Finset.Ico (3 * (z.val / 3)) (3 * (z.val / 3) + 3) := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
        have : x.val / 3 = z.val / 3 := not_not.mp (no x hx z hz)
        rw [Finset.mem_Ico]
        omega
      have := Finset.card_le_card small
      rw [Finset.card_image_of_injective _ Fin.val_injective, hs, Nat.card_Ico] at this
      omega
    · exact a (congrArg Fin.val e)
    · rw [Set.ncard_eq_toFinset_card']
      decide
    · have : Set.range (fun x : Fin 20 => (⟨x.val / 3, by omega⟩ : Fin 7)) = Set.univ := by
        rw [Set.range_eq_univ]
        decide
      rw [this]
      simp

end Arche.Drills.Items.HowFewColours
