import Arche.Lessons.First.W9Graphs.OpenEuler
import Arche.Lessons.First.W9Graphs.TourClaim

set_option autoImplicit false

open SimpleGraph

universe u

namespace Arche.Drills.Items.LineOnce

open Arche.Lessons.First.W9Graphs

/-!
Certificates for the drills of `library/drills/dev.comb.graphs.eulerian.every-line-once.yaml`.

A figure is a `SimpleGraph`, a stroke is a `SimpleGraph.Walk`, and `w.IsEulerian` says that it uses
every edge exactly once. `OpenEuler.Covers W` says that the walks in the list `W` together use every
edge exactly once.
-/

/-- All lines can be drawn in one stroke, each once. -/
def OneStroke {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (a b : V) (w : G.Walk a b), w.IsEulerian

/-- The smallest number of strokes with which all lines are drawn, each once, is `k`. -/
def Strokes {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsLeast {k | ∃ W : List (OpenEuler.Stroke G), OpenEuler.Covers W ∧ W.length = k} k

section General
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of odd points. -/
def odd (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun x => Odd (G.degree x)).card

/-- The numbers of lines that end at the points. -/
def degrees (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ := Finset.univ.val.map fun x => G.degree x

omit [DecidableEq V] in
lemma odd_eq : odd G = (degrees G).countP Odd := by
  rw [degrees, Multiset.countP_map]
  rfl

/-- A point with an odd number of lines is the beginning or the end of the stroke. -/
lemma odd_is_end {a b : V} (w : G.Walk a b) (h : w.IsEulerian) (x : V) (hx : Odd (G.degree x)) :
    x = a ∨ x = b := by
  have := ((OpenEuler.odd_iff (OpenEuler.covers_single.mpr h) x).mp hx).pos
  simpa [OpenEuler.ends] using List.count_pos_iff.mp this

/-- A connected figure can be drawn in one stroke exactly if it has at most two odd points. -/
lemma stroke_iff (con : G.Connected) : OneStroke G ↔ odd G ≤ 2 := by
  constructor
  · rintro ⟨a, b, w, h⟩
    refine (Finset.card_le_card (t := {a, b}) fun x hx => ?_).trans Finset.card_le_two
    simpa using odd_is_end w h x (Finset.mem_filter.mp hx).2
  · intro h
    obtain ⟨k, hk⟩ := OpenEuler.open_euler (G := G).2.2
    change odd G = _ at hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · have even (x : V) : Even (G.degree x) := by
        rw [← Nat.not_odd_iff_even]
        exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hk) (Finset.mem_univ x)
      obtain ⟨x, w, hw⟩ := (Arche.Lessons.Graphs.Eulerian.circuit con).mpr even
      exact ⟨x, x, w, hw⟩
    · obtain ⟨a, b, w, -, hw⟩ := (OpenEuler.open_euler.2.1 con).mpr hk
      exact ⟨a, b, w, hw⟩

/-- With `2 k` odd points, where `k` is not `0`, one needs exactly `k` strokes. -/
lemma strokes (con : G.Connected) {k : ℕ} (hk : 1 ≤ k) (h : odd G = 2 * k) : Strokes G k := by
  obtain ⟨h1, h2⟩ := OpenEuler.open_euler.1 con k hk h
  refine ⟨h1, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact (h2 W hW).1

end General

/-- A graph is connected if one can go from each point but `o` to a point of smaller rank. -/
lemma connected_of {V : Type*} {G : SimpleGraph V} (o : V) (rank : V → ℕ)
    (down : ∀ v, v = o ∨ ∃ w, G.Adj v w ∧ rank w < rank v) : G.Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨o, fun v => ?_⟩
  induction h : rank v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases down v with rfl | ⟨w, a, lt⟩
    · exact .refl _
    · exact (ih _ (h ▸ lt) w rfl).trans a.symm.reachable

/-! ### Which points are ends? -/

/-- A point `0` that is joined with three other ones. -/
def star : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel star.Adj := fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0)))

/-- Two points `0`, `1`, and three points `2`, `3`, `4` that are each joined with both of them. -/
def threeWays : SimpleGraph (Fin 5) where
  Adj i j := i.val < 2 ∧ 2 ≤ j.val ∨ j.val < 2 ∧ 2 ≤ i.val
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel threeWays.Adj := fun i j =>
  inferInstanceAs (Decidable (i.val < 2 ∧ 2 ≤ j.val ∨ j.val < 2 ∧ 2 ≤ i.val))

/-- Drill `dev.comb.graphs.eulerian.every-line-once/which-in-one-stroke`. No connected figure with the
numbers `3, 3, 3, 3` or `1, 1, 1, 3` can be drawn in one stroke, and every one with `2, 2, 2, 3, 3` or
`4, 4, 4, 4, 4` can. All four kinds exist: two
points with three ways between them, each through one more point, four points with all lines (a square with both
diagonals), five points with all lines, and a star. The reasons: an odd point is an end of the stroke,
the second and the fourth kind have four odd points, and in general at most two are possible. -/
theorem which_in_one_stroke :
    (∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
      (degrees G = {2, 2, 2, 3, 3} → OneStroke G) ∧
      (degrees G = {3, 3, 3, 3} → odd G = 4 ∧ ¬OneStroke G) ∧
      (degrees G = {4, 4, 4, 4, 4} → OneStroke G) ∧
      (degrees G = {1, 1, 1, 3} → odd G = 4 ∧ ¬OneStroke G) ∧
      (∀ (a b : V) (w : G.Walk a b), w.IsEulerian → ∀ x, Odd (G.degree x) → x = a ∨ x = b) ∧
      (OneStroke G ↔ odd G ≤ 2)) ∧
    (threeWays.Connected ∧ degrees threeWays = {2, 2, 2, 3, 3}) ∧
    ((⊤ : SimpleGraph (Fin 4)).Connected ∧ degrees (⊤ : SimpleGraph (Fin 4)) = {3, 3, 3, 3}) ∧
    ((⊤ : SimpleGraph (Fin 5)).Connected ∧ degrees (⊤ : SimpleGraph (Fin 5)) = {4, 4, 4, 4, 4}) ∧
    (star.Connected ∧ degrees star = {1, 1, 1, 3}) := by
  refine ⟨fun V _ _ G _ con => ?_, ⟨?_, by decide⟩, ⟨connected_top, by decide⟩,
    ⟨connected_top, by decide⟩, ⟨connected_of 0 Fin.val (by decide), by decide⟩⟩
  · rw [stroke_iff con, odd_eq]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
      fun _ _ => odd_is_end, Iff.rfl⟩ <;>
      rw [h] <;> decide
  · exact connected_of 0 ![0, 2, 1, 1, 1] (by decide)

/-- The edges at `x` are counted by the degree if the walk uses them all, each once. -/
lemma degree_of_all {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {a b : V}
    (w : G.Walk a b) (nd : w.edges.Nodup) (x : V) (all : ∀ y, G.Adj x y → s(x, y) ∈ w.edges) :
    (w.edges.countP fun e => x ∈ e) = G.degree x := by
  rw [← card_incidenceFinset_eq_degree, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_incidenceFinset]
  constructor
  · exact fun h => ⟨w.edges_subset_edgeSet h.1, h.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h2
    exact ⟨all y h1, h2⟩

/-- Drill `dev.comb.graphs.eulerian.every-line-once/until-stuck`. The answer is no. In every graph
with even degrees, also in an infinite one, a walk without a repeated line that cannot go on has come
back to its beginning. But in the two triangles `0, 1, 2` and `0, 3, 4`, a connected graph with even
degrees, the walk `1, 2, 0, 1` repeats no line and cannot go on, and it has used no line of the second
triangle. -/
theorem until_stuck :
    (∀ (V : Type u) (G : SimpleGraph V) [G.LocallyFinite], (∀ x, Even (G.degree x)) →
      ∀ (a b : V) (w : G.Walk a b), w.IsTrail → (∀ y, G.Adj b y → s(b, y) ∈ w.edges) → a = b) ∧
    (TourClaim.G.edgeSet = {s(0, 1), s(1, 2), s(2, 0), s(0, 3), s(3, 4), s(4, 0)} ∧
      TourClaim.G.Connected ∧ (∀ x, Even (TourClaim.G.degree x)) ∧
      ∃ w : TourClaim.G.Walk 1 1, w.support = [1, 2, 0, 1] ∧ w.IsTrail ∧
        (∀ y, TourClaim.G.Adj 1 y → s(1, y) ∈ w.edges) ∧
        s(0, 3) ∉ w.edges ∧ s(3, 4) ∉ w.edges ∧ s(4, 0) ∉ w.edges ∧ ¬w.IsEulerian) := by
  refine ⟨fun V G _ even a b w tr all => ?_, TourClaim.edges, TourClaim.connected, TourClaim.even,
    Walk.ofSupport [1, 2, 0, 1] (by decide) (by decide), by decide,
    (Walk.isTrail_def _).mpr (by decide), by decide, by decide, by decide, by decide, fun h => ?_⟩
  · classical
    by_contra ne
    have h1 := OpenEuler.visits w b
    rw [degree_of_all w tr.edges_nodup b all] at h1
    simp only [List.count_cons, List.count_nil, beq_iff_eq, ne, ite_true, ite_false] at h1
    obtain ⟨k, hk⟩ := even b
    omega
  · have : s(0, 3) ∈ (Walk.ofSupport (G := TourClaim.G) [1, 2, 0, 1] (by decide) (by decide)).edges :=
      h.mem_edges_iff.mpr (by decide)
    revert this
    decide

/-! ### How many strokes? -/

/-- The corners and edges of a cube: a corner has three coordinates with two values each, and an edge
joins two corners that differ in exactly one coordinate. -/
def cube : SimpleGraph (Fin 3 → Bool) where
  Adj p q := (Finset.univ.filter fun i => p i ≠ q i).card = 1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cube.Adj := fun p q =>
  inferInstanceAs (Decidable ((Finset.univ.filter fun i => p i ≠ q i).card = 1))

/-- The corners and edges of an octahedron: on each of three axes there are two opposite corners, and
an edge joins two corners on different axes. -/
def octahedron : SimpleGraph (Fin 3 × Bool) where
  Adj p q := p.1 ≠ q.1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel octahedron.Adj := fun p q => inferInstanceAs (Decidable (p.1 ≠ q.1))

lemma cube_connected : cube.Connected :=
  connected_of (fun _ => false) (fun p => (Finset.univ.filter fun i => p i = true).card) (by decide)

/-- Drill `dev.comb.graphs.eulerian.every-line-once/cube-and-octahedron`. The cube needs `4` strokes
and the octahedron `1`. The cube has `8` corners with `3` edges each. The octahedron has `6` corners
with `4` edges each, and one closed stroke is enough; it consists of two tips, which are not joined, and
a square whose four corners are joined with both tips. -/
theorem cube_and_octahedron :
    Strokes cube 4 ∧ Strokes octahedron 1 ∧
    (cube.Connected ∧ Fintype.card (Fin 3 → Bool) = 8 ∧ (∀ x, cube.degree x = 3) ∧ odd cube = 8) ∧
    (octahedron.Connected ∧ Fintype.card (Fin 3 × Bool) = 6 ∧ (∀ x, octahedron.degree x = 4) ∧
      (∃ (x : Fin 3 × Bool) (w : octahedron.Walk x x), w.IsEulerian)) ∧
    (¬octahedron.Adj (2, false) (2, true) ∧
      (∀ s x, x.1 ≠ 2 → octahedron.Adj (2, s) x) ∧
      (∀ x y, x.1 ≠ 2 ∧ y.1 ≠ 2 → (octahedron.Adj x y ↔ s(x, y) ∈
        [s((0, false), (1, false)), s((1, false), (0, true)), s((0, true), (1, true)),
          s((1, true), (0, false))]))) := by
  have con : octahedron.Connected :=
    connected_of (0, false) (fun p => if p = (0, false) then 0 else if p.1 = 0 then 2 else 1)
      (by decide)
  have deg : ∀ x, octahedron.degree x = 4 := by decide
  obtain ⟨x, w, hw⟩ := (Arche.Lessons.Graphs.Eulerian.circuit con).mpr
    fun x => by rw [deg x]; decide
  have eight : odd cube = 8 := by decide
  refine ⟨strokes cube_connected (by decide) eight, ⟨?_, ?_⟩,
    ⟨cube_connected, by decide, by decide, eight⟩, ⟨con, by decide, deg, x, w, hw⟩, by decide,
    by decide, by decide⟩
  · exact ⟨[⟨x, x, w⟩], OpenEuler.covers_single.mpr hw, rfl⟩
  · rintro _ ⟨W, hW, rfl⟩
    by_contra h
    obtain rfl : W = [] := List.length_eq_zero_iff.mp (by omega)
    have := hW.2 s((0, false), (1, false)) (by decide)
    simp [OpenEuler.used] at this

/-- A square of the chessboard, by its row and its column. -/
abbrev Square := Fin 8 × Fin 8

/-- Two rows, or two columns, at the distance `d`. -/
def Apart (d : ℕ) (i j : Fin 8) : Prop := i.val + d = j.val ∨ j.val + d = i.val

instance (d : ℕ) (i j : Fin 8) : Decidable (Apart d i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Two squares are joined if a knight goes from one to the other: two squares straight and one to the
side. -/
def knight : SimpleGraph Square where
  Adj c d := (Apart 2 c.1 d.1 ∧ Apart 1 c.2 d.2) ∨ (Apart 1 c.1 d.1 ∧ Apart 2 c.2 d.2)
  symm := ⟨fun c d h => by unfold Apart at *; omega⟩
  loopless := ⟨fun c h => by unfold Apart at h; omega⟩

instance : DecidableRel knight.Adj := fun c d => inferInstanceAs
  (Decidable ((Apart 2 c.1 d.1 ∧ Apart 1 c.2 d.2) ∨ (Apart 1 c.1 d.1 ∧ Apart 2 c.2 d.2)))

/-- The number of moves that the knight needs from the square `(0, 0)`, row by row. -/
def moves : List ℕ :=
  [0, 3, 2, 3, 2, 3, 4, 5,
    3, 4, 1, 2, 3, 4, 3, 4,
    2, 1, 4, 3, 2, 3, 4, 5,
    3, 2, 3, 2, 3, 4, 3, 4,
    2, 3, 2, 3, 4, 3, 4, 5,
    3, 4, 3, 4, 3, 4, 5, 4,
    4, 3, 4, 3, 4, 5, 4, 5,
    5, 4, 5, 4, 5, 4, 5, 6]

/-- The four corners. -/
def Corner (c : Square) : Prop := (c.1 = 0 ∨ c.1 = 7) ∧ (c.2 = 0 ∨ c.2 = 7)

/-- The squares at the edge of the board that are next to a corner. -/
def NextToCorner (c : Square) : Prop :=
  ((c.1 = 0 ∨ c.1 = 7) ∧ (c.2 = 1 ∨ c.2 = 6)) ∨ ((c.1 = 1 ∨ c.1 = 6) ∧ (c.2 = 0 ∨ c.2 = 7))

instance : DecidablePred Corner := fun _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred NextToCorner := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Drill `dev.comb.graphs.eulerian.every-line-once/moves-of-a-knight`. From `8` squares the knight has
an odd number of moves, and `4` walks are needed. The graph is connected. From a corner there are `2`
moves, from a square next to a corner at the edge `3`, there are `8` of these, and from all others there
are `4`, `6` or `8` moves. -/
theorem moves_of_a_knight :
    odd knight = 8 ∧ Strokes knight 4 ∧ knight.Connected ∧
    (∀ c, Corner c → knight.degree c = 2) ∧
    (∀ c, NextToCorner c → knight.degree c = 3) ∧
    (Finset.univ.filter NextToCorner).card = 8 ∧
    (∀ c, ¬Corner c → ¬NextToCorner c →
      knight.degree c = 4 ∨ knight.degree c = 6 ∨ knight.degree c = 8) := by
  have eight : odd knight = 8 := by decide +kernel
  have con : knight.Connected :=
    connected_of (0, 0) (fun c => moves.getD (8 * c.1 + c.2) 0) (by decide +kernel)
  exact ⟨eight, strokes con (by decide) eight, con, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ### Lines or points? -/

/-- Drill `dev.comb.graphs.eulerian.every-line-once/round-trip-on-the-cube`. The answer is yes, though
three edges meet at each corner. The way goes around the bottom square through three edges, up, around
the top square through three edges in the opposite direction, and down. It is a cycle, it visits each of
the eight corners exactly once, and it uses `8` of the `12` edges. The third coordinate says whether a
corner is above. -/
theorem round_trip_on_the_cube :
    (∀ x, cube.degree x = 3) ∧ cube.edgeSet.ncard = 12 ∧
    ∃ w : cube.Walk ![false, false, false] ![false, false, false],
      w.support = [![false, false, false], ![true, false, false], ![true, true, false],
        ![false, true, false], ![false, true, true], ![true, true, true], ![true, false, true],
        ![false, false, true], ![false, false, false]] ∧
      w.IsCycle ∧ (∀ x, w.support.tail.count x = 1) ∧ w.length = 8 := by
  refine ⟨by decide, by rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide,
    Walk.ofSupport [![false, false, false], ![true, false, false], ![true, true, false],
      ![false, true, false], ![false, true, true], ![true, true, true], ![true, false, true],
      ![false, false, true], ![false, false, false]] (by decide) (by decide),
    Walk.support_ofSupport _ _, ?_, by decide, by decide⟩
  have test : ∀ {v : Fin 3 → Bool} (w : cube.Walk v v),
      w.edges.Nodup ∧ w.length ≠ 0 ∧ w.support.tail.Nodup → w.IsCycle := fun w h =>
    (Walk.isCycle_def w).mpr ⟨(Walk.isTrail_def w).mpr h.1, fun e => h.2.1 (e ▸ rfl), h.2.2⟩
  exact test _ (by decide)

end Arche.Drills.Items.LineOnce
