import Arche.Developments.WhichSignIsWrong.Claim3
import Arche.Lessons.Heights.Camps
import Arche.Lessons.Heights.Cube
import Arche.Lessons.Heights.Misprint
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Real.Basic

/-! Certificates for the fixed drills of `dev.comb.heights.loops.which-sign-is-wrong`. Differences
(`IsDiff`), their sums along walks (`sum`) and what it means that they come from heights
(`FromHeights`) are defined in `Arche.Lessons.Heights.Basic`. The places `A, B, C, D` of a drill are
`0, 1, 2, 3` here. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhichSignIsWrong

open Arche.Lessons.Heights Arche.Lessons.Heights.Basic

/-! ### Where is the mistake? -/

/-- The beginning and the end of the road with the given number: `A → B`, `B → C`, `C → D`, `D → A`
and `A → C`. -/
def ends : Fin 5 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]

/-- The four villages and the five roads. -/
def villages : SimpleGraph (Fin 4) where
  Adj x y := ∃ i, ends i = (x, y) ∨ ends i = (y, x)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨by decide⟩

instance : DecidableRel villages.Adj := fun x y =>
  inferInstanceAs (Decidable (∃ i, ends i = (x, y) ∨ ends i = (y, x)))

/-- The differences given by the signs on the five roads. -/
def signs (w : Fin 5 → ℝ) (x y : Fin 4) : ℝ :=
  match x, y with
  | 0, 1 => w 0 | 1, 0 => -w 0
  | 1, 2 => w 1 | 2, 1 => -w 1
  | 2, 3 => w 2 | 3, 2 => -w 2
  | 3, 0 => w 3 | 0, 3 => -w 3
  | 0, 2 => w 4 | 2, 0 => -w 4
  | _, _ => 0

/-- What the five signs say. -/
def said : Fin 5 → ℝ := ![5, -1, 2, -7, 4]

/-- The round trip `A → B → C → A`. -/
def first : villages.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))

/-- The round trip `A → C → D → A`. -/
def second : villages.Walk 0 0 :=
  .cons (v := 2) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))

theorem first_sum (w : Fin 5 → ℝ) : sum (signs w) first = w 0 + w 1 - w 4 := by
  change w 0 + (w 1 + (-w 4 + 0)) = _; ring

theorem second_sum (w : Fin 5 → ℝ) : sum (signs w) second = w 4 + w 2 + w 3 := by
  change w 4 + (w 2 + (w 3 + 0)) = _; ring

theorem signs_isDiff (w : Fin 5 → ℝ) : IsDiff villages (signs w) := by
  intro x y _
  fin_cases x <;> fin_cases y <;> simp [signs]

/-- The signs fit together if and only if both round trips have the sum `0`. -/
theorem fit_iff (w : Fin 5 → ℝ) :
    FromHeights villages (signs w) ↔ w 0 + w 1 - w 4 = 0 ∧ w 4 + w 2 + w 3 = 0 := by
  constructor
  · intro H
    exact ⟨(first_sum w).symm.trans (Loops.closed H first),
      (second_sum w).symm.trans (Loops.closed H second)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨![0, w 0, w 4, w 4 + w 2], fun x y e => ?_⟩
    fin_cases x <;> fin_cases y <;>
      first | exact absurd e (by decide) | (simp [signs]; done) | (simp [signs]; linarith)

/-- A cycle that takes one of the two roads at `D` takes the other one too. -/
theorem both_roads {x : Fin 4} (p : villages.Walk x x) (hp : p.IsCycle) :
    s(2, 3) ∈ p.edges ↔ s(3, 0) ∈ p.edges := by
  have key : (3 : Fin 4) ∈ p.support → p.toSubgraph.neighborSet 3 = {0, 2} := by
    intro h
    refine Set.eq_of_subset_of_ncard_le (fun y hy => ?_) ?_ (Set.toFinite _)
    · have := p.toSubgraph.adj_sub hy
      revert this; clear * -; revert y; decide
    · rw [hp.ncard_neighborSet_toSubgraph_eq_two h, Set.ncard_pair (by decide)]
  have mem : ∀ y, s(3, y) ∈ p.edges ↔ y ∈ p.toSubgraph.neighborSet 3 := by
    intro y
    rw [← SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Subgraph.mem_edgeSet]
    rfl
  constructor
  · intro h
    rw [mem, key (p.snd_mem_support_of_mem_edges h)]
    simp
  · intro h
    rw [Sym2.eq_swap, mem, key (p.fst_mem_support_of_mem_edges h)]
    simp

/-- `who-can-it-be`: the first round trip has the sum `0` and the second one `-1`. If only the sign
`i` is changed, to `v`, all signs fit if and only if this is `C → D` with `3` or `D → A` with `-6`.
So exactly the third and the fourth sign can be the wrong one. No cycle separates these two roads. -/
theorem who_can_it_be :
    (IsDiff villages (signs said) ∧ sum (signs said) first = 0 ∧ sum (signs said) second = -1) ∧
    (∀ (i : Fin 5) (v : ℝ), FromHeights villages (signs (Function.update said i v)) ↔
      (i = 2 ∧ v = 3) ∨ (i = 3 ∧ v = -6)) ∧
    (∀ i : Fin 5, (∃ v : ℝ, FromHeights villages (signs (Function.update said i v))) ↔
      i = 2 ∨ i = 3) ∧
    (∀ (x : Fin 4) (p : villages.Walk x x), p.IsCycle →
      (s(2, 3) ∈ p.edges ↔ s(3, 0) ∈ p.edges)) := by
  have key : ∀ (i : Fin 5) (v : ℝ), FromHeights villages (signs (Function.update said i v)) ↔
      (i = 2 ∧ v = 3) ∨ (i = 3 ∧ v = -6) := by
    intro i v
    rw [fit_iff]
    fin_cases i <;> simp [Function.update, said] <;> norm_num <;>
      first
        | (constructor <;> intro h <;> linarith)
        | (intro h h'; linarith)
  refine ⟨⟨signs_isDiff _, ?_, ?_⟩, key, fun i => ?_, fun x p => both_roads p⟩
  · rw [first_sum]; norm_num [said]
  · rw [second_sum]; norm_num [said]
  · simp only [key]
    constructor
    · rintro ⟨v, ⟨h, -⟩ | ⟨h, -⟩⟩
      exacts [.inl h, .inr h]
    · rintro (h | h)
      exacts [⟨3, .inl ⟨h, rfl⟩⟩, ⟨-6, .inr ⟨h, rfl⟩⟩]

open Misprint in
/-- `repair-the-tower`: four signs around the tower fit together if and only if they add up to `0`.
At first all say `4`. The signs fit if any one flight becomes `12` steps down, if all become level,
and if any two neighbouring flights become `4` steps down. They do not fit if one flight becomes
level, whichever it is, nor if all become `4` steps down. -/
theorem repair_the_tower :
    (∀ w : Fin 4 → ℝ, FromHeights road4 (roadSigns w) ↔ w 0 + w 1 + w 2 + w 3 = 0) ∧
    (∀ i, FromHeights road4 (roadSigns (Function.update (fun _ => (4 : ℝ)) i (-12)))) ∧
    FromHeights road4 (roadSigns fun _ => (0 : ℝ)) ∧
    (∀ i, ¬ FromHeights road4 (roadSigns (Function.update (fun _ => (4 : ℝ)) i 0))) ∧
    (∀ i, FromHeights road4
      (roadSigns (Function.update (Function.update (fun _ => (4 : ℝ)) i (-4)) (i + 1) (-4)))) ∧
    ¬ FromHeights road4 (roadSigns fun _ => (-4 : ℝ)) := by
  have key : ∀ w : Fin 4 → ℝ,
      FromHeights road4 (roadSigns w) ↔ w 0 + w 1 + w 2 + w 3 = 0 := fun w => by
    rw [round_enough, round_sum]
  refine ⟨key, ?_⟩
  simp only [key]
  refine ⟨fun i => ?_, by norm_num, fun i => ?_, fun i => ?_, by norm_num⟩ <;>
    fin_cases i <;> simp [Function.update] <;> norm_num

/-! ### What is enough? -/

/-- `climb-and-close`: on every graph, if `h` are heights with the given differences along a round
trip through `a`, `b`, `c`, `d` and `a` has the height `10`, then `c` has the height `8` and one
climbs `-2` from `d` to `a`. Such heights exist. -/
theorem climb_and_close :
    (∀ {V : Type*} (G : SimpleGraph V) (s : V → V → ℝ) (h : V → ℝ),
      (∀ x y, G.Adj x y → s x y = h y - h x) →
      ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
        s a b = 3 → s b c = -5 → s c d = 4 → h a = 10 → h c = 8 ∧ s d a = -2) ∧
    (∃ h : Fin 4 → ℝ, h 1 - h 0 = 3 ∧ h 2 - h 1 = -5 ∧ h 3 - h 2 = 4 ∧ h 0 = 10) := by
  refine ⟨fun G s h H a b c d e1 e2 e3 e4 h1 h2 h3 h0 => ?_, ![10, 13, 8, 12], ?_⟩
  · rw [H _ _ e1] at h1
    rw [H _ _ e2] at h2
    rw [H _ _ e3] at h3
    rw [H _ _ e4]
    constructor <;> linarith
  · refine ⟨?_, ?_, ?_, rfl⟩ <;> simp <;> norm_num

open Misprint in
/-- `which-follow`: on every connected graph the first, the second and the fourth condition guarantee
heights, for values in every abelian group. The third one does not: on a cycle with four vertices
there are real differences and a closed walk that uses every edge and has the sum `0`, but there are
no heights. In fact every walk followed by the same walk backwards has the sum `0`, whatever the
differences are. -/
theorem which_follow :
    (∀ {V : Type*} (G : SimpleGraph V) {A : Type*} [AddCommGroup A] (d : V → V → A),
      G.Connected → IsDiff G d →
        ((∀ (x : V) (p : G.Walk x x), p.IsCycle → sum d p = 0) → FromHeights G d) ∧
        (G.IsAcyclic → FromHeights G d) ∧
        ((∃ o : V, ∀ p : G.Walk o o, sum d p = 0) → FromHeights G d) ∧
        (∀ (x y : V) (p : G.Walk x y), sum d (p.append p.reverse) = 0)) ∧
    (∃ d : Fin 4 → Fin 4 → ℝ, road4.Connected ∧ IsDiff road4 d ∧
      (∃ p : road4.Walk 0 0, (∀ e ∈ road4.edgeSet, e ∈ p.edges) ∧ sum d p = 0) ∧
      ¬ FromHeights road4 d) := by
  refine ⟨fun G A _ d hG hd => ⟨(Loops.fromHeights_iff_cycles hd).2, fun hT => ?_, ?_,
    fun x y p => ?_⟩, roadSigns fun _ => 4, ?_, roadSigns_isDiff _,
    ⟨round.append round.reverse, ?_, ?_⟩, ?_⟩
  · exact (Loops.fromHeights_iff_cycles hd).2 fun x p hp => (hT p hp).elim
  · rintro ⟨o, ho⟩
    refine Loops.step4 hd fun x p => ?_
    obtain ⟨q⟩ := hG.preconnected o x
    have := ho (q.append (p.append q.reverse))
    rwa [sum_append, sum_append, sum_reverse hd, add_left_comm, add_neg_cancel, add_zero] at this
  · rw [sum_append, sum_reverse hd, add_neg_cancel]
  · have h : ∀ x, road4.Reachable 0 x := by
      have h : ∀ x : Fin 4, x ∈ round.support := by decide
      exact fun x => ⟨round.takeUntil x (h x)⟩
    exact ⟨fun x y => (h x).symm.trans (h y)⟩
  · intro e he
    rw [SimpleGraph.Walk.edges_append, List.mem_append]
    left
    revert he; revert e; decide
  · rw [sum_append, sum_reverse (roadSigns_isDiff _), add_neg_cancel]
  · rw [round_enough, round_sum]; norm_num

/-! ### Count the tests -/

/-- There are `k` closed walks on `G` that are enough: all differences on `G` with values in `A` that
have the sum `0` along these `k` walks come from heights. -/
def Enough {V : Type*} (G : SimpleGraph V) (A : Type*) [AddCommGroup A] (k : ℕ) : Prop :=
  ∃ (o : Fin k → V) (W : ∀ j, G.Walk (o j) (o j)),
    ∀ d : V → V → A, IsDiff G d → (∀ j, sum d (W j) = 0) → FromHeights G d

/-- On a connected graph with `n` vertices and `m` edges the smallest number is `m - n + 1`. -/
theorem least {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected) (A : Type*)
    [AddCommGroup A] [Nontrivial A] :
    IsLeast {k | Enough G A k} (Nat.card G.edgeSet + 1 - Nat.card V) := by
  constructor
  · obtain ⟨T, le, hT⟩ := hG.exists_isTree_le
    obtain ⟨x, y, num⟩ := Tree.numbering le hT
    exact ⟨x, Tree.trip le hT num, fun d hd => (Tree.step2 le hT num hd).2⟩
  · rintro k ⟨o, W, H⟩
    by_contra hk
    obtain ⟨d, hd, h0, hn⟩ := Tree.fewer G hG A (k := k) (by omega) o W
    exact hn (H d hd h0)

theorem cycle_edges : Nat.card (SimpleGraph.cycleGraph 100).edgeSet = 100 := by
  have h := (SimpleGraph.cycleGraph 100).sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun v _ => SimpleGraph.cycleGraph_degree_three_le (n := 97) (v := v)] at h
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  simp at h
  omega

/-- `how-many-tests`: on a connected graph with `n` vertices and `m` edges the smallest number of
closed walks that is enough is `m - n + 1`. This gives `1` for a cycle with `100` vertices, `5` for
the cube, `6` for five vertices of which any two are neighbours, and `0` for every tree with `30`
vertices. The numbers may be real, or in any abelian group with more than one element. -/
theorem how_many_tests (A : Type*) [AddCommGroup A] [Nontrivial A] :
    (∀ {V : Type*} [Finite V] (G : SimpleGraph V), G.Connected →
      IsLeast {k | Enough G A k} (Nat.card G.edgeSet + 1 - Nat.card V)) ∧
    IsLeast {k | Enough (SimpleGraph.cycleGraph 100) A k} 1 ∧
    (Nat.card Cube.Corner = 8 ∧ Nat.card Cube.cube.edgeSet = 12 ∧
      IsLeast {k | Enough Cube.cube A k} 5) ∧
    IsLeast {k | Enough (⊤ : SimpleGraph (Fin 5)) A k} 6 ∧
    (∀ {V : Type*} (T : SimpleGraph V), T.IsTree → Nat.card V = 30 →
      IsLeast {k | Enough T A k} 0) := by
  refine ⟨fun G hG => least hG A, ?_, ⟨Cube.corners, Cube.edges, ?_⟩, ?_, fun {V} T hT hV => ?_⟩
  · have := least (SimpleGraph.connected_cycleGraph_add_one (n := 99)) A
    rwa [cycle_edges, Nat.card_fin] at this
  · have := least Cube.connected A
    rwa [Cube.corners, Cube.edges] at this
  · have := least (SimpleGraph.connected_top (V := Fin 5)) A
    rwa [Nat.card_eq_fintype_card (α := (⊤ : SimpleGraph (Fin 5)).edgeSet),
      ← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Nat.card_fin, Fintype.card_fin] at this
  · have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have h := least hT.connected A
    have e := hT.ncard_edgeSet_add_one
    rwa [Nat.card_coe_set_eq, e, Nat.sub_self] at h

/-- The numbers `t` on the tree `T` and `c i` on the other edges, from `x i` to `y i`, are all
together the differences of some heights. -/
def Fits {V : Type*} {r : ℕ} (T : SimpleGraph V) (x y : Fin r → V) (t : V → V → ℝ)
    (c : Fin r → ℝ) : Prop :=
  ∃ h : V → ℝ, (∀ u v, T.Adj u v → t u v = h v - h u) ∧ ∀ i, c i = h (y i) - h (x i)

/-- `fill-the-rest`: let `T` be a spanning tree of a graph with `n` vertices and `m ≥ n` edges, and
let `t` be any real numbers on the edges of `T`. As soon as one height is chosen, `t` determines all
heights. There is exactly one way to write numbers on the other edges, with chosen directions, such
that all numbers are differences of heights. So there is not none, nor are there infinitely many.
The number `m - n + 1` of the other edges is another one if `m > n`, but the same one if `m = n`. -/
theorem fill_the_rest {V : Type*} [Finite V] (G T : SimpleGraph V) (le : T ≤ G) (hT : T.IsTree)
    (hm : Nat.card V ≤ Nat.card G.edgeSet) {r : ℕ} (x y : Fin r → V)
    (num : Tree.Numbered G T x y) (t : V → V → ℝ) (ht : IsDiff T t) :
    (∀ (o : V) (s : ℝ), ∃! h : V → ℝ, (∀ u v, T.Adj u v → t u v = h v - h u) ∧ h o = s) ∧
    (∃! c, Fits T x y t c) ∧
    Nat.card {c // Fits T x y t c} = 1 ∧ ¬ Infinite {c // Fits T x y t c} ∧
    (r + Nat.card V = Nat.card G.edgeSet + 1 ∧ 1 ≤ r ∧
      (Nat.card {c // Fits T x y t c} = r ↔ Nat.card G.edgeSet = Nat.card V)) := by
  have H : FromHeights T t :=
    (Loops.fromHeights_iff_cycles ht).2 fun _ p hp => (hT.isAcyclic p hp).elim
  have heights := fun (o : V) (s : ℝ) => Loops.step5 H hT.connected o s
  have one : ∃! c, Fits T x y t c := by
    obtain ⟨o⟩ := hT.connected.nonempty
    obtain ⟨h, hh⟩ := H
    refine ⟨fun i => h (y i) - h (x i), ⟨h, hh, fun _ => rfl⟩, ?_⟩
    rintro c ⟨h', hh', hc⟩
    -- raise `h` until it agrees with `h'` at `o`
    have e : h' = fun v => h v + (h' o - h o) :=
      (heights o (h' o)).unique ⟨hh', rfl⟩ ⟨fun u v e => by rw [hh u v e]; ring, by ring⟩
    funext i
    rw [hc i, congrFun e (y i), congrFun e (x i)]
    ring
  have card : Nat.card {c // Fits T x y t c} = 1 := by
    obtain ⟨c, hc, u⟩ := one
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨c, hc⟩, fun c' => Subtype.ext (u c'.1 c'.2)⟩
  have n := Tree.count le hT num
  refine ⟨heights, one, card, fun _ => ?_, n, by omega, by rw [card]; omega⟩
  rw [Nat.card_eq_zero_of_infinite] at card
  omega

open Misprint in
/-- The round road `A → B → C → D → A` as a walk on the graph with the hut. -/
def ring : hut.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
    (.cons (v := 0) (by decide) .nil)))

open Misprint in
/-- `three-and-the-road`: the sum around the round road is the sum of the sums around the four
triangles, all taken in the same sense. So if it is `0` and the sums around all triangles but the
`k`-th are `0`, whichever this is, then all eight signs fit together. -/
theorem three_and_the_road {A : Type*} [AddCommGroup A] (d : Fin 5 → Fin 5 → A)
    (hd : IsDiff hut d) :
    sum d ring = ∑ i, sum d (triangle i) ∧
    ∀ k : Fin 4, (∀ i, i ≠ k → sum d (triangle i) = 0) → sum d ring = 0 →
      sum d (triangle k) = 0 ∧ FromHeights hut d := by
  let w : Fin 8 → A := fun i => d (Misprint.ends i).1 (Misprint.ends i).2
  have same : ∀ {x y} (p : hut.Walk x y), sum d p = sum (Misprint.signs w) p := fun p =>
    sum_congr (eq_signs hd) p
  have total : sum d ring = ∑ i, sum d (triangle i) := by
    simp only [same]
    change _ = ∑ i, tests w i
    rw [tests_eq, Fin.sum_univ_four]
    change w 0 + (w 1 + (w 2 + (w 3 + 0))) =
      (w 0 + w 5 - w 4) + (w 1 + w 6 - w 5) + (w 2 + w 7 - w 6) + (w 3 + w 4 - w 7)
    abel
  refine ⟨total, fun k H h => ?_⟩
  have hk : sum d (triangle k) = 0 := by
    rwa [total, Finset.sum_eq_single k (fun i _ hi => H i hi) (by simp)] at h
  refine ⟨hk, ?_⟩
  obtain ⟨g, hg⟩ := (enough w).2 fun i => by
    rw [tests, ← same]
    by_cases hi : i = k
    · rw [hi, hk]
    · exact H i hi
  exact ⟨g, fun x y e => (eq_signs hd x y e).trans (hg x y e)⟩

/-! ### Around the hole -/

open Paving Developments.WhichSignIsWrong.Claim3

/-- A closed walk may begin at any of its vertices; its sum is the same. -/
theorem sum_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A : Type*} [AddCommGroup A]
    (d : V → V → A) {x : V} (p : G.Walk x x) (y : V) (hy : y ∈ p.support) :
    sum d (p.rotate y hy) = sum d p := by
  rw [SimpleGraph.Walk.rotate, sum_append, add_comm, ← sum_append, SimpleGraph.Walk.take_spec]

/-- The walk once counterclockwise around the lower left stone of the yard and its neighbour to the
right, taken together. -/
def pair : (grid 3 3).Walk (pt 0 0 (by omega) (by omega)) (pt 0 0 (by omega) (by omega)) :=
  .cons (right (by omega) (by omega)) (.cons (right (by omega) (by omega))
    (.cons (up (by omega) (by omega)) (.cons (right (by omega) (by omega)).symm
      (.cons (right (by omega) (by omega)).symm (.cons (up (by omega) (by omega)).symm .nil)))))

/-- `three-walks`: in the yard of three times three stones the middle one, with the lower left corner
`(1, 1)`, is missing. The walks may begin at any of their corners. Once counterclockwise along the
border one climbs `5`, clockwise `-5`, twice counterclockwise `10`, and around the two stones `0` in
either direction. The line from the hole to the right is crossed once upwards by the border, and not
at all, on balance, by the walk around the two stones. Such signs exist. -/
theorem three_walks :
    (∀ d : Place 3 3 → Place 3 3 → ℝ, IsDiff (grid 3 3) d →
      (∀ i j hi hj, (i, j) ≠ (1, 1) → sum d (around (a := 3) (b := 3) i j hi hj) = 0) →
      sum d (around 1 1 (by omega) (by omega)) = 5 →
      (∀ x hx, sum d ((border 3 3).rotate x hx) = 5 ∧
        sum d ((border 3 3).rotate x hx).reverse = -5 ∧
        sum d (((border 3 3).rotate x hx).append ((border 3 3).rotate x hx)) = 10) ∧
      (∀ x hx, sum d (pair.rotate x hx) = 0 ∧ sum d (pair.rotate x hx).reverse = 0)) ∧
    (w 1 1 (border 3 3) = 1 ∧ w 1 1 pair = 0) ∧
    (∃ d : Place 3 3 → Place 3 3 → ℝ, IsDiff (grid 3 3) d ∧
      (∀ i j hi hj, (i, j) ≠ (1, 1) → sum d (around (a := 3) (b := 3) i j hi hj) = 0) ∧
      sum d (around 1 1 (by omega) (by omega)) = 5) := by
  have w1 : w 1 1 (border 3 3) = 1 := by rw [← jump_walk]; decide
  have w0 : w 1 1 pair = 0 := by rw [← jump_walk]; decide
  obtain ⟨-, one, every⟩ := paving 3 3 ℝ
  refine ⟨fun d hd H h5 => ?_, ⟨w1, w0⟩, every 1 1 (by omega) (by omega) 5⟩
  obtain ⟨walks, -⟩ := one d hd 1 1 (by omega) (by omega) 5 H h5
  have b : sum d (border 3 3) = 5 := by rw [walks, w1, one_smul]
  have c : sum d pair = 0 := by rw [walks, w0, zero_smul]
  refine ⟨fun x hx => ⟨?_, ?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [sum_rotate, b]
  · rw [sum_reverse hd, sum_rotate, b]
  · rw [sum_append, sum_rotate, b]; norm_num
  · rw [sum_rotate, c]
  · rw [sum_reverse hd, sum_rotate, c, neg_zero]

/-- `two-holes`: in every rectangular yard, wherever the two holes `(p, q)` and `(p', q')` are, the
sum along the border is `0`, so it is not `6` and does not depend on the holes; and the signs do not
come from heights. Such signs exist for any two holes. -/
theorem two_holes (a b p q p' q' : ℕ) (hp : p + 1 ≤ a) (hq : q + 1 ≤ b) (hp' : p' + 1 ≤ a)
    (hq' : q' + 1 ≤ b) (hne : (p, q) ≠ (p', q')) :
    (∀ d : Place a b → Place a b → ℝ, IsDiff (grid a b) d →
      (∀ i j hi hj, (i, j) ≠ (p, q) → (i, j) ≠ (p', q') →
        sum d (around (a := a) (b := b) i j hi hj) = 0) →
      sum d (around p q hp hq) = 3 → sum d (around p' q' hp' hq') = -3 →
      (∀ x hx, sum d ((border a b).rotate x hx) = 0) ∧ ¬ FromHeights (grid a b) d) ∧
    (∃ d : Place a b → Place a b → ℝ, IsDiff (grid a b) d ∧
      (∀ i j hi hj, (i, j) ≠ (p, q) → (i, j) ≠ (p', q') →
        sum d (around (a := a) (b := b) i j hi hj) = 0) ∧
      sum d (around p q hp hq) = 3 ∧ sum d (around p' q' hp' hq') = -3) := by
  obtain ⟨-, -, every⟩ := paving a b ℝ
  constructor
  · intro d hd H h3 h3'
    refine ⟨fun x hx => ?_, fun h => ?_⟩
    · rw [sum_rotate, sum_border hd, ← Finset.sum_product', Finset.univ_product_univ]
      have ne : ((⟨p, hp⟩, ⟨q, hq⟩) : Fin a × Fin b) ≠ (⟨p', hp'⟩, ⟨q', hq'⟩) := by
        simpa [Prod.ext_iff, Fin.ext_iff] using hne
      rw [Finset.sum_eq_add_of_mem _ _ (Finset.mem_univ _) (Finset.mem_univ _) ne, h3, h3',
        add_neg_cancel]
      rintro ⟨i, j⟩ - ⟨h1, h2⟩
      refine H _ _ _ _ ?_ ?_
      · simpa [Prod.ext_iff, Fin.ext_iff] using h1
      · simpa [Prod.ext_iff, Fin.ext_iff] using h2
    · rw [Loops.closed h] at h3
      norm_num at h3
  · obtain ⟨d, h1, h2, h3⟩ := every p q hp hq 3
    obtain ⟨d', h1', h2', h3'⟩ := every p' q' hp' hq' (-3)
    refine ⟨fun x y => d x y + d' x y, fun x y e => ?_, fun i j hi hj n n' => ?_, ?_, ?_⟩
    · simp only [h1 x y e, h1' x y e]
      ring
    · rw [sum_add, h2 _ _ _ _ n, h2' _ _ _ _ n', add_zero]
    · rw [sum_add, h3, h2' _ _ _ _ hne, add_zero]
    · rw [sum_add, h3', h2 _ _ _ _ hne.symm, zero_add]

/-! ### Friends and enemies -/

/-- The number of pairs of enemies in the case `c`. -/
noncomputable def pairs {V : Type*} {G : SimpleGraph V} (c : G.edgeSet → Bool) : ℕ :=
  Nat.card {e // c e = true}

/-- A ring of `n` people whose edges are the `n` pairs `i, i + 1`: the case is given by `n` signs. -/
theorem ring_case {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} (f : Fin n → G.edgeSet)
    (hf : Function.Bijective f) (hs : ∀ i, (f i).1 = s(i, i + 1)) (c : G.edgeSet → Bool) :
    pairs c = (Finset.univ.filter fun i => c (f i) = true).card ∧
    ∀ L : Fin n → Bool, Camps.Fits c L ↔
      ∀ i, (c (f i) = false → L i = L (i + 1)) ∧ (c (f i) = true → L i ≠ L (i + 1)) := by
  constructor
  · rw [pairs, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ((Equiv.ofBijective f hf).subtypeEquiv fun _ => Iff.rfl)).symm
  · intro L
    constructor
    · intro H i
      have e : G.Adj i (i + 1) := by
        rw [← SimpleGraph.mem_edgeSet, ← hs]; exact (f i).2
      have : f i = ⟨s(i, i + 1), e⟩ := Subtype.ext (hs i)
      rw [this]
      exact H _ _ e
    · intro H x y e
      obtain ⟨i, hi⟩ := hf.2 ⟨s(x, y), e⟩
      have h : s(x, y) = s(i, i + 1) := by rw [← hs, hi]
      rw [← hi]
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact H _
      · exact ⟨fun t => ((H _).1 t).symm, fun t => ((H _).2 t).symm⟩

/-- The edges of the ring of five. -/
def five (i : Fin 5) : (SimpleGraph.cycleGraph 5).edgeSet :=
  ⟨s(i, i + 1), by revert i; decide⟩

/-- The edges of the triangle. -/
def three (i : Fin 3) : (⊤ : SimpleGraph (Fin 3)).edgeSet :=
  ⟨s(i, i + 1), by revert i; decide⟩

theorem five_bijective : Function.Bijective five := by
  constructor
  · intro i j h
    have := congrArg Subtype.val h
    revert this; clear * -; revert i j
    simp only [five]; decide
  · rintro ⟨e, he⟩
    have : ∃ i : Fin 5, s(i, i + 1) = e := by revert e; decide
    obtain ⟨i, hi⟩ := this
    exact ⟨i, Subtype.ext hi⟩

theorem three_bijective : Function.Bijective three := by
  constructor
  · intro i j h
    have := congrArg Subtype.val h
    revert this; clear * -; revert i j
    simp only [three]; decide
  · rintro ⟨e, he⟩
    have : ∃ i : Fin 3, s(i, i + 1) = e := by revert e; decide
    obtain ⟨i, hi⟩ := this
    exact ⟨i, Subtype.ext hi⟩

/-- Two signs `true` on a ring of five: a division, tried out in all cases. -/
theorem table5 : ∀ s : Fin 5 → Bool, (Finset.univ.filter fun i => s i = true).card = 2 →
    ∃ L : Fin 5 → Bool, ∀ i, (s i = false → L i = L (i + 1)) ∧ (s i = true → L i ≠ L (i + 1)) := by
  decide

/-- One sign `true` on a ring of three: no division. -/
theorem table31 : ∀ s : Fin 3 → Bool, (Finset.univ.filter fun i => s i = true).card = 1 →
    ¬ ∃ L : Fin 3 → Bool, ∀ i, (s i = false → L i = L (i + 1)) ∧ (s i = true → L i ≠ L (i + 1)) := by
  decide

/-- Two signs `true` on a ring of three: a division. -/
theorem table32 : ∀ s : Fin 3 → Bool, (Finset.univ.filter fun i => s i = true).card = 2 →
    ∃ L : Fin 3 → Bool, ∀ i, (s i = false → L i = L (i + 1)) ∧ (s i = true → L i ≠ L (i + 1)) := by
  decide

/-- `possible-camps`: a division is possible if and only if the number of pairs of enemies is even on
every cycle. It is always possible for a ring of five with exactly two pairs of enemies, for three
who know each other with exactly two pairs of enemies, and for a tree, with seven pairs of enemies or
any other number. It is not possible for a ring of five enemies, and never for three who know each
other with exactly one pair of enemies. -/
theorem possible_camps :
    (∀ {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → Bool), (∃ L, Camps.Fits c L) ↔
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even (Camps.enemies c p)) ∧
    (∀ c : (SimpleGraph.cycleGraph 5).edgeSet → Bool, pairs c = 2 → ∃ L, Camps.Fits c L) ∧
    (¬ ∃ L, Camps.Fits (G := SimpleGraph.cycleGraph 5) (fun _ => true) L) ∧
    (∀ c : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool, pairs c = 1 → ¬ ∃ L, Camps.Fits c L) ∧
    (∀ c : (⊤ : SimpleGraph (Fin 3)).edgeSet → Bool, pairs c = 2 → ∃ L, Camps.Fits c L) ∧
    (∀ {V : Type*} (T : SimpleGraph V), T.IsTree → ∀ c : T.edgeSet → Bool,
      (pairs c = 7 → ∃ L, Camps.Fits c L) ∧ ∃ L, Camps.Fits c L) := by
  have r5 := ring_case five five_bijective fun _ => rfl
  have r3 := ring_case three three_bijective fun _ => rfl
  refine ⟨fun G c => Camps.partA c, fun c h => ?_, ?_, fun c h => ?_, fun c h => ?_,
    fun T hT c => ⟨fun _ => ?_, ?_⟩⟩
  · rw [(r5 c).1] at h
    simp only [(r5 c).2]
    exact table5 (fun i => c (five i)) h
  · simp only [(r5 _).2]
    decide
  · rw [(r3 c).1] at h
    simp only [(r3 c).2]
    exact table31 (fun i => c (three i)) h
  · rw [(r3 c).1] at h
    simp only [(r3 c).2]
    exact table32 (fun i => c (three i)) h
  · exact (Camps.partA c).2 fun _ p hp => (hT.isAcyclic p hp).elim
  · exact (Camps.partA c).2 fun _ p hp => (hT.isAcyclic p hp).elim

end Arche.Drills.Items.WhichSignIsWrong
