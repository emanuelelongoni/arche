import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Arche.Lessons.First.W9Graphs.Connected

set_option autoImplicit false

open SimpleGraph

universe u

namespace Arche.Drills.Items.EveryPoint

/-!
Certificates for the drills of `library/drills/dev.comb.graphs.connected.every-point.yaml`.

A graph is a `SimpleGraph`, a walk is a `SimpleGraph.Walk`, and `w.support` is the list of the points
that it visits, in order. `G.Reachable x y` says that a walk leads from `x` to `y`, and the components
are the classes of this relation, `G.ConnectedComponent`.
-/

/-! ### Go from point to point -/

/-- The numbers `2, 3, …, 12`. -/
abbrev Num := {n : ℕ // 2 ≤ n ∧ n ≤ 12}

/-- Two different numbers from `2` to `12` are neighbours if they have a common divisor greater than
`1`. -/
def common : SimpleGraph Num where
  Adj a b := a ≠ b ∧ ∃ d, 1 < d ∧ d ∣ a.1 ∧ d ∣ b.1
  symm := ⟨fun _ _ ⟨h, d, h1, h2, h3⟩ => ⟨h.symm, d, h1, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A common divisor greater than `1` exists exactly if the greatest one is greater than `1`. -/
theorem common_adj (a b : Num) : common.Adj a b ↔ a.1 ≠ b.1 ∧ 1 < Nat.gcd a.1 b.1 := by
  constructor
  · rintro ⟨h, d, h1, h2, h3⟩
    exact ⟨fun e => h (Subtype.ext e), h1.trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by have := a.2; omega)) (Nat.dvd_gcd h2 h3))⟩
  · rintro ⟨h, h1⟩
    exact ⟨fun e => h (congrArg _ e), _, h1, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

/-- Every number but `7` and `11` is connected with `6`. -/
theorem reach_six (a : Num) (h7 : a.1 ≠ 7) (h11 : a.1 ≠ 11) :
    common.Reachable a ⟨6, by omega⟩ := by
  obtain ⟨n, hn⟩ := a
  have ten : common.Reachable ⟨10, by omega⟩ ⟨6, by omega⟩ :=
    ((common_adj _ _).mpr (by dsimp only; decide)).reachable
  dsimp only at h7 h11
  by_cases h6 : n = 6
  · subst h6; exact .refl _
  by_cases h5 : n = 5
  · subst h5
    exact (((common_adj _ ⟨10, by omega⟩).mpr (by dsimp only; decide)).reachable).trans ten
  · refine ((common_adj _ _).mpr ?_).reachable
    obtain ⟨h2, h12⟩ := hn
    interval_cases n <;> first | omega | (dsimp only; decide)

/-- Drill `dev.comb.graphs.connected.every-point/common-divisors`. The graph has `3` components, and a
shortest walk from `5` to `9` has `3` steps. `7` and `11` have no neighbours, and all other numbers are
connected with each other. Even numbers are neighbours of each other, `3` and `9` are neighbours of
`6`, the only neighbour of `5` is `10`, and `10` and `9` are not neighbours. `5, 10, 6, 9` is a walk. -/
theorem common_divisors :
    Nat.card common.ConnectedComponent = 3 ∧
    IsLeast {k | ∃ w : common.Walk ⟨5, by omega⟩ ⟨9, by omega⟩, w.length = k} 3 ∧
    (∀ a : Num, ¬common.Adj ⟨7, by omega⟩ a ∧ ¬common.Adj ⟨11, by omega⟩ a) ∧
    (∀ a b : Num, a.1 ≠ 7 → a.1 ≠ 11 → b.1 ≠ 7 → b.1 ≠ 11 → common.Reachable a b) ∧
    (∀ a b : Num, a ≠ b → Even a.1 → Even b.1 → common.Adj a b) ∧
    (common.Adj ⟨3, by omega⟩ ⟨6, by omega⟩ ∧ common.Adj ⟨9, by omega⟩ ⟨6, by omega⟩) ∧
    (∀ a : Num, common.Adj ⟨5, by omega⟩ a ↔ a.1 = 10) ∧
    ¬common.Adj ⟨10, by omega⟩ ⟨9, by omega⟩ ∧
    ∃ w : common.Walk ⟨5, by omega⟩ ⟨9, by omega⟩, w.support.map Subtype.val = [5, 10, 6, 9] := by
  have alone : ∀ a : Num, ¬common.Adj ⟨7, by omega⟩ a ∧ ¬common.Adj ⟨11, by omega⟩ a := by
    rintro ⟨n, h2, h12⟩
    rw [common_adj, common_adj]
    dsimp only
    interval_cases n <;> decide
  have five : ∀ a : Num, common.Adj ⟨5, by omega⟩ a ↔ a.1 = 10 := by
    rintro ⟨n, h2, h12⟩
    rw [common_adj]
    dsimp only
    interval_cases n <;> decide
  have others : ∀ a b : Num, a.1 ≠ 7 → a.1 ≠ 11 → b.1 ≠ 7 → b.1 ≠ 11 → common.Reachable a b :=
    fun a b h1 h2 h3 h4 => (reach_six a h1 h2).trans (reach_six b h3 h4).symm
  have a1 : common.Adj ⟨5, by omega⟩ ⟨10, by omega⟩ := (five _).mpr rfl
  have a2 : common.Adj ⟨10, by omega⟩ ⟨6, by omega⟩ := (common_adj _ _).mpr (by decide)
  have a3 : common.Adj ⟨6, by omega⟩ ⟨9, by omega⟩ := (common_adj _ _).mpr (by decide)
  have no : ¬common.Adj ⟨10, by omega⟩ ⟨9, by omega⟩ := by rw [common_adj]; decide
  refine ⟨?_, ⟨⟨.cons a1 (.cons a2 (.cons a3 .nil)), rfl⟩, ?_⟩, alone, others, ?_, ?_, five, no,
    .cons a1 (.cons a2 (.cons a3 .nil)), rfl⟩
  · -- the function that is `1` at `7`, `2` at `11` and `0` elsewhere names the component
    let g (a : Num) : Fin 3 := if a.1 = 7 then 1 else if a.1 = 11 then 2 else 0
    have same (a b : Num) (e : common.Adj a b) : g a = g b := by
      have h1 : a.1 ≠ 7 := fun h => (alone b).1 ((Subtype.ext h : a = ⟨7, by omega⟩) ▸ e)
      have h2 : a.1 ≠ 11 := fun h => (alone b).2 ((Subtype.ext h : a = ⟨11, by omega⟩) ▸ e)
      have h3 : b.1 ≠ 7 := fun h => (alone a).1 ((Subtype.ext h : b = ⟨7, by omega⟩) ▸ e.symm)
      have h4 : b.1 ≠ 11 := fun h => (alone a).2 ((Subtype.ext h : b = ⟨11, by omega⟩) ▸ e.symm)
      simp [g, h1, h2, h3, h4]
    let f : common.ConnectedComponent → Fin 3 := ConnectedComponent.lift g
      fun a b w _ => Arche.Lessons.First.W9Graphs.Connected.along g same w
    have bij : Function.Bijective f := by
      constructor
      · intro c d
        induction c using ConnectedComponent.ind with | _ a
        induction d using ConnectedComponent.ind with | _ b
        intro h
        change g a = g b at h
        apply ConnectedComponent.sound
        by_cases h1 : a.1 = 7 <;> by_cases h2 : a.1 = 11 <;> by_cases h3 : b.1 = 7 <;>
          by_cases h4 : b.1 = 11 <;> simp [g, h1, h2, h3, h4] at h
        all_goals first
          | omega
          | exact (Subtype.ext (h1.trans h3.symm) : a = b) ▸ .refl _
          | exact (Subtype.ext (h2.trans h4.symm) : a = b) ▸ .refl _
          | exact others a b h1 h2 h3 h4
      · intro i
        fin_cases i
        · exact ⟨common.connectedComponentMk ⟨6, by omega⟩, rfl⟩
        · exact ⟨common.connectedComponentMk ⟨7, by omega⟩, rfl⟩
        · exact ⟨common.connectedComponentMk ⟨11, by omega⟩, rfl⟩
    rw [Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_fin]
  · -- the first step goes to `10`, and `9` is neither `10` nor a neighbour of it
    rintro k ⟨w, rfl⟩
    have long (x : Num) (hx : x.1 = 10) (u : common.Walk x ⟨9, by omega⟩) : 2 ≤ u.length := by
      by_contra short
      have : u.length = 0 ∨ u.length = 1 := by omega
      rcases this with h | h
      · have := congrArg Subtype.val (Walk.eq_of_length_eq_zero h)
        dsimp only at this
        omega
      · exact no ((Subtype.ext hx : x = ⟨10, by omega⟩) ▸ Walk.adj_of_length_eq_one h)
    match w with
    | .cons e v => exact Nat.succ_le_succ (long _ ((five _).mp e) v)
  · intro a b ne ha hb
    exact ⟨ne, 2, by omega, ha.two_dvd, hb.two_dvd⟩
  · exact ⟨(common_adj _ _).mpr (by decide), (common_adj _ _).mpr (by decide)⟩

/-- The list of points `l` is a path in `G`: consecutive points are neighbours, and all points are
different. -/
def IsPathIn {V : Type*} (G : SimpleGraph V) (l : List V) : Prop := l.IsChain G.Adj ∧ l.Nodup

/-- `IsPathIn` is what Mathlib calls the support of a path. -/
theorem isPathIn_iff {V : Type*} (G : SimpleGraph V) (l : List V) (ne : l ≠ []) :
    IsPathIn G l ↔ ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.support = l := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, Walk.ofSupport l ne h1, by rw [Walk.isPath_def, Walk.support_ofSupport]; exact h2,
      Walk.support_ofSupport ne h1⟩
  · rintro ⟨x, y, p, hp, rfl⟩
    exact ⟨p.isChain_adj_support, hp.support_nodup⟩

/-- The graph on the six letters `0 = a, 1 = b, …, 5 = f` that has only the lines
`ab, bc, cd, db, be, ec, cf` of the walk. -/
def onlyWalk : SimpleGraph (Fin 6) :=
  fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 1), s(1, 4), s(4, 2), s(2, 5)}

instance : DecidableRel onlyWalk.Adj := fun a b => by
  unfold onlyWalk
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  infer_instance

/-- Drill `dev.comb.graphs.connected.every-point/leave-out-the-loop`. Different letters are different
points. In every graph with the walk `a, b, c, d, b, e, c, f`, both `a, b, e, c, f` and `a, b, c, f`
are paths. For `a, c, f` and `a, b, d, e, c, f` this is not certain: in the graph that has only the
lines of the walk they are not, since `ac` and `de` are not lines there; in the graph with all lines
they are. -/
theorem leave_out_the_loop :
    (∀ (V : Type*) (G : SimpleGraph V) (a b c d e f : V), [a, b, c, d, e, f].Nodup →
      ∀ w : G.Walk a f, w.support = [a, b, c, d, b, e, c, f] →
        IsPathIn G [a, b, e, c, f] ∧ IsPathIn G [a, b, c, f]) ∧
    ((∃ w : onlyWalk.Walk 0 5, w.support = [0, 1, 2, 3, 1, 4, 2, 5]) ∧
      ¬onlyWalk.Adj 0 2 ∧ ¬IsPathIn onlyWalk [0, 2, 5] ∧
      ¬onlyWalk.Adj 3 4 ∧ ¬IsPathIn onlyWalk [0, 1, 3, 4, 2, 5]) ∧
    ((∃ w : (⊤ : SimpleGraph (Fin 6)).Walk 0 5, w.support = [0, 1, 2, 3, 1, 4, 2, 5]) ∧
      IsPathIn (⊤ : SimpleGraph (Fin 6)) [0, 2, 5] ∧
      IsPathIn (⊤ : SimpleGraph (Fin 6)) [0, 1, 3, 4, 2, 5]) := by
  refine ⟨fun V G a b c d e f diff w hw => ?_, ⟨?_, by decide, ?_, by decide, ?_⟩, ?_, ?_, ?_⟩
  · have chain := w.isChain_adj_support
    rw [hw] at chain
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at chain
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at diff
    unfold IsPathIn
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true]
    have : e ≠ c := fun h => diff.2.2.1.2.1 h.symm
    tauto
  · exact ⟨Walk.ofSupport [0, 1, 2, 3, 1, 4, 2, 5] (by decide) (by decide),
      Walk.support_ofSupport _ _⟩
  · unfold IsPathIn; decide
  · unfold IsPathIn; decide
  · exact ⟨Walk.ofSupport [0, 1, 2, 3, 1, 4, 2, 5] (by decide) (by decide),
      Walk.support_ofSupport _ _⟩
  · unfold IsPathIn; decide
  · unfold IsPathIn; decide

/-! ### What never changes? -/

/-- A position of three coins in a row: `true` is heads up. -/
abbrev Coins := Fin 3 → Bool

/-- The number of heads. -/
def heads (p : Coins) : ℕ := (Finset.univ.filter fun i => p i = true).card

/-- Two positions are neighbours if one comes from the other by turning over exactly two coins. -/
def turns : SimpleGraph Coins where
  Adj p q := (Finset.univ.filter fun i => p i ≠ q i).card = 2
  symm := ⟨fun p q h => by simpa only [ne_comm] using h⟩
  loopless := ⟨fun p h => by simp at h⟩

instance : DecidableRel turns.Adj := fun p q => by unfold turns; infer_instance

/-- A position can be reached from another exactly if both numbers of heads are odd or both even. -/
theorem turns_reach (p q : Coins) : turns.Reachable p q ↔ heads p % 2 = heads q % 2 := by
  constructor
  · rintro ⟨w⟩
    exact Arche.Lessons.First.W9Graphs.Connected.along (fun p => heads p % 2) (by decide) w
  · intro h
    have : ∀ p q : Coins, heads p % 2 = heads q % 2 → p = q ∨ turns.Adj p q := by decide
    rcases this p q h with rfl | e
    · exact .refl _
    · exact e.reachable

/-- Drill `dev.comb.graphs.connected.every-point/coins`. There are `8` positions. From three heads one
reaches `4`, the beginning included, and there are `2` components. A move changes the number of heads by
`2` or not at all, so it stays odd or stays even. The positions reached are the beginning and the three
with one head; the other four have an even number of heads and are connected with each other. -/
theorem coins :
    Nat.card Coins = 8 ∧
    Nat.card {p : Coins // turns.Reachable (fun _ => true) p} = 4 ∧
    Nat.card turns.ConnectedComponent = 2 ∧
    (∀ p q, turns.Adj p q → heads q = heads p + 2 ∨ heads p = heads q + 2 ∨ heads p = heads q) ∧
    (∀ p q, turns.Adj p q → heads p % 2 = heads q % 2) ∧
    (∀ p, turns.Reachable (fun _ => true) p ↔ p = (fun _ => true) ∨ heads p = 1) ∧
    Nat.card {p : Coins // heads p = 1} = 3 ∧
    Nat.card {p : Coins // ¬turns.Reachable (fun _ => true) p} = 4 ∧
    (∀ p, ¬turns.Reachable (fun _ => true) p → Even (heads p)) ∧
    (∀ p q, ¬turns.Reachable (fun _ => true) p → ¬turns.Reachable (fun _ => true) q →
      turns.Reachable p q) := by
  simp only [turns_reach]
  refine ⟨by simp, by rw [Nat.card_eq_fintype_card]; decide, ?_, by decide, by decide, by decide,
    by rw [Nat.card_eq_fintype_card]; decide, by rw [Nat.card_eq_fintype_card]; decide,
    by decide, by decide⟩
  let f : turns.ConnectedComponent → Fin 2 := ConnectedComponent.lift
    (fun p => ⟨heads p % 2, Nat.mod_lt _ (by omega)⟩)
    fun p q w _ => Fin.ext ((turns_reach p q).mp ⟨w⟩)
  have bij : Function.Bijective f := by
    constructor
    · intro c d
      induction c using ConnectedComponent.ind with | _ p
      induction d using ConnectedComponent.ind with | _ q
      intro h
      exact ConnectedComponent.sound ((turns_reach p q).mpr (congrArg Fin.val h))
    · intro i
      fin_cases i
      · exact ⟨turns.connectedComponentMk fun _ => false, by decide⟩
      · exact ⟨turns.connectedComponentMk fun _ => true, by decide⟩
  rw [Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Drill `dev.comb.graphs.connected.every-point/not-connected`. In every graph with at least three
points, finite or not, options 0 and 2 prove that it is not connected: a point without neighbours
cannot be left, and a function that is the same at neighbours keeps its value along every walk. Options
1 and 3 do not: the path with four points `0, 1, 2, 3` is connected, `0` and `2` are different and not
neighbours, and there are lines inside `{0, 1}` and inside `{2, 3}`; and there is a line across. -/
theorem not_connected :
    (∀ (V : Type*) (G : SimpleGraph V), (∃ x y z : V, x ≠ y ∧ y ≠ z ∧ x ≠ z) →
      -- option 0
      ((∃ v, ∀ w, ¬G.Adj v w) → ¬G.Connected) ∧
      (∀ v, (∀ w, ¬G.Adj v w) → ∀ w, G.Reachable v w → w = v) ∧
      -- option 2
      (∀ (W : Type*) (f : V → W), (∀ x y, G.Adj x y → f x = f y) →
        ((∃ x y, f x ≠ f y) → ¬G.Connected) ∧
        ∀ (x y : V) (w : G.Walk x y), ∀ z ∈ w.support, f z = f x)) ∧
    -- options 1 and 3
    ((pathGraph 4).Connected ∧
      (∃ x y : Fin 4, x ≠ y ∧ ¬(pathGraph 4).Adj x y) ∧
      ∃ A B : Set (Fin 4), Disjoint A B ∧ A ∪ B = Set.univ ∧
        (∃ x ∈ A, ∃ y ∈ A, (pathGraph 4).Adj x y) ∧ (∃ x ∈ B, ∃ y ∈ B, (pathGraph 4).Adj x y) ∧
        ∃ x ∈ A, ∃ y ∈ B, (pathGraph 4).Adj x y) := by
  constructor
  · rintro V G ⟨x, y, z, hxy, hyz, hxz⟩
    have stay : ∀ v, (∀ w, ¬G.Adj v w) → ∀ w, G.Reachable v w → w = v := by
      rintro v h w ⟨p⟩
      cases p with
      | nil => rfl
      | cons e _ => exact (h _ e).elim
    refine ⟨?_, stay, fun W f same => ⟨?_, fun x y w z hz => ?_⟩⟩
    · rintro ⟨v, h⟩ con
      exact hxy ((stay v h x (con.preconnected v x)).trans (stay v h y (con.preconnected v y)).symm)
    · rintro ⟨a, b, ne⟩ con
      obtain ⟨w⟩ := con.preconnected a b
      exact ne (Arche.Lessons.First.W9Graphs.Connected.along f same w)
    · classical
      exact (Arche.Lessons.First.W9Graphs.Connected.along f same (w.takeUntil z hz)).symm
  · refine ⟨connected_pathGraph.mpr (by omega), ⟨0, 2, by decide, by rw [pathGraph_adj]; decide⟩,
      {0, 1}, {2, 3}, ?_, ?_, ⟨0, by simp, 1, by simp, by rw [pathGraph_adj]; decide⟩,
      ⟨2, by simp, 3, by simp, by rw [pathGraph_adj]; decide⟩,
      ⟨1, by simp, 2, by simp, by rw [pathGraph_adj]; decide⟩⟩
    · rw [Set.disjoint_left]; intro x; fin_cases x <;> simp
    · ext x; fin_cases x <;> simp

/-- All neighbours of a point lie in its component, and it is not its own neighbour: so it has fewer
neighbours than its component has points. -/
theorem neighbours_lt {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard < (G.connectedComponentMk v).supp.ncard := by
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun w (hw : G.Adj v w) => ConnectedComponent.sound hw.reachable.symm, fun h => ?_⟩
  exact G.loopless.irrefl v (h (rfl : v ∈ (G.connectedComponentMk v).supp))

/-- Two groups of five points, each with all lines inside and none between them. -/
def twoGroups : SimpleGraph (Fin 2 × Fin 5) where
  Adj x y := x ≠ y ∧ x.1 = y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Drill `dev.comb.graphs.connected.every-point/five-neighbours`. A graph with `10` points in which
every point has at least `5` neighbours is connected. In a graph with `10` points that is not connected
some component has at most `5` points, and a point in a component with at most `5` points has at most `4`
neighbours. With `4` instead of `5` it is false: two separate groups of five points. -/
theorem five_neighbours :
    (∀ (V : Type u) (G : SimpleGraph V), Nat.card V = 10 →
      (∀ v, 5 ≤ (G.neighborSet v).ncard) → G.Connected) ∧
    (∀ (V : Type u) (G : SimpleGraph V), Nat.card V = 10 → ¬G.Connected →
      ∃ c : G.ConnectedComponent, c.supp.ncard ≤ 5) ∧
    (∀ (V : Type u) (G : SimpleGraph V), Nat.card V = 10 → ∀ (c : G.ConnectedComponent),
      c.supp.ncard ≤ 5 → ∀ v ∈ c.supp, G.neighborSet v ⊆ c.supp ∧ (G.neighborSet v).ncard ≤ 4) ∧
    (Nat.card (Fin 2 × Fin 5) = 10 ∧ (∀ v, (twoGroups.neighborSet v).ncard = 4) ∧
      ¬twoGroups.Connected) := by
  have small : ∀ (V : Type u) (G : SimpleGraph V), Nat.card V = 10 → ¬G.Connected →
      ∃ c : G.ConnectedComponent, c.supp.ncard ≤ 5 := by
    intro V G hV not
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have : Nonempty V := (Nat.card_pos_iff.mp (by omega)).1
    have : ¬G.Preconnected := fun h => not ⟨h⟩
    simp only [Preconnected, not_forall] at this
    obtain ⟨x, y, hxy⟩ := this
    have dis : Disjoint (G.connectedComponentMk x).supp (G.connectedComponentMk y).supp := by
      rw [Set.disjoint_left]
      intro z hx hy
      exact hxy (ConnectedComponent.exact (hx.symm.trans hy))
    have sum := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
    have le := Set.ncard_le_card ((G.connectedComponentMk x).supp ∪ (G.connectedComponentMk y).supp)
    by_cases h : (G.connectedComponentMk x).supp.ncard ≤ 5
    · exact ⟨_, h⟩
    · exact ⟨G.connectedComponentMk y, by omega⟩
  have four : ∀ (V : Type u) (G : SimpleGraph V), Nat.card V = 10 → ∀ (c : G.ConnectedComponent),
      c.supp.ncard ≤ 5 → ∀ v ∈ c.supp,
        G.neighborSet v ⊆ c.supp ∧ (G.neighborSet v).ncard ≤ 4 := by
    rintro V G hV c hc v rfl
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have := neighbours_lt G v
    exact ⟨fun w (hw : G.Adj v w) => ConnectedComponent.sound hw.reachable.symm, by omega⟩
  refine ⟨fun V G hV h => ?_, small, four, by simp, fun v => ?_, fun con => ?_⟩
  · by_contra not
    obtain ⟨c, hc⟩ := small V G hV not
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have := (four V G hV c hc v hv).2
    have := h v
    omega
  · have : twoGroups.neighborSet v = ↑(Finset.univ.filter fun w => v ≠ w ∧ v.1 = w.1) := by
      ext w; simp [twoGroups]
    rw [this, Set.ncard_coe_finset]
    clear this; revert v; decide
  · obtain ⟨w⟩ := con.preconnected (0, 0) (1, 0)
    have := Arche.Lessons.First.W9Graphs.Connected.along (G := twoGroups) Prod.fst (fun _ _ h => h.2) w
    exact absurd this (by decide)

end Arche.Drills.Items.EveryPoint
