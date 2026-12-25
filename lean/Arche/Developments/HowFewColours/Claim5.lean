import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowFewColours.Claim5

/-!
Certificate for the claim `m5` of `dev.comb.graphs.colouring.how-few-colours`, on the assignments of the
inquiry `graph-means`.

The rings are Mathlib's cycle graphs, and `⊕g` puts two graphs side by side without lines between them.
The five things are `0, …, 4`.

That the graph of the pairs has no homomorphism to the ring with five points is proved without a search
through the maps. In the ring, the points of a closed walk with five steps are all different. In the
graph of the pairs, two different points are neighbours or lie on a closed walk with five steps. So a
homomorphism would send the ten pairs to ten different points of the ring.
-/

open SimpleGraph

/-- Two separate triangles. -/
abbrev twoTriangles : SimpleGraph (Fin 3 ⊕ Fin 3) := cycleGraph 3 ⊕g cycleGraph 3

/-- A pair from five things: a subset with two elements. -/
abbrev Pair : Type := {s : Finset (Fin 5) // s.card = 2}

/-- The graph of the pairs: two pairs are joined if they are disjoint. -/
def pairs : SimpleGraph Pair where
  Adj s t := Disjoint s.1 t.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have := s.2
    rw [disjoint_self.mp h] at this
    simp at this⟩

instance : DecidableRel pairs.Adj := fun s t => inferInstanceAs (Decidable (Disjoint s.1 t.1))

/-- Every point of the two triangles has two neighbours. -/
theorem two_regular : twoTriangles.IsRegularOfDegree 2 := by
  have one : ∀ i : Fin 3, ((cycleGraph 3).neighborFinset i).card = 2 := by decide
  rintro (i | i)
  · have e : twoTriangles.neighborFinset (.inl i) =
        ((cycleGraph 3).neighborFinset i).map Function.Embedding.inl := by
      ext (j | j) <;> simp
    rw [← card_neighborFinset_eq_degree, e, Finset.card_map, one]
  · have e : twoTriangles.neighborFinset (.inr i) =
        ((cycleGraph 3).neighborFinset i).map Function.Embedding.inr := by
      ext (j | j) <;> simp
    rw [← card_neighborFinset_eq_degree, e, Finset.card_map, one]

/-- One of the two graphs contains three points that are neighbours of each other, the other does not. -/
theorem not_iso : IsEmpty (cycleGraph 6 ≃g twoTriangles) := by
  have no : ∀ x y z : Fin 6, (cycleGraph 6).Adj x y → (cycleGraph 6).Adj y z →
      ¬ (cycleGraph 6).Adj x z := by decide
  refine ⟨fun f => no (f.symm (.inl 0)) (f.symm (.inl 1)) (f.symm (.inl 2)) ?_ ?_ ?_⟩ <;>
    exact f.symm.map_adj_iff.mpr (by change (cycleGraph 3).Adj _ _; decide)

/-- Notes in a group: choose a point `o` and put `p x = g o x`. -/
theorem group_notes {X H : Type*} [Group H] (g : X → X → H)
    (h : ∀ x y z, g x y * g y z = g x z) : ∃ p : X → H, ∀ x y, g x y = (p x)⁻¹ * p y := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨o⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim⟩
  · exact ⟨g o, fun x y => by rw [← h o x y, inv_mul_cancel_left]⟩

/-- Notes that are numbers. Only different points and triangles with three different corners are used. -/
theorem real_notes {X : Type*} (a : X → X → ℝ) (anti : ∀ x y, x ≠ y → a x y = -a y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → z ≠ x → a x y + a y z + a z x = 0) :
    ∃ p : X → ℝ, ∀ x y, x ≠ y → a x y = p y - p x := by
  classical
  rcases isEmpty_or_nonempty X with _ | ⟨⟨o⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim⟩
  refine ⟨fun x => if x = o then 0 else a o x, fun x y ne => ?_⟩
  by_cases hx : x = o
  · subst hx
    simp [ne.symm]
  by_cases hy : y = o
  · subst hy
    simp [hx, anti x y ne]
  · have := tri o x y (Ne.symm hx) ne hy
    have := anti y o hy
    simp only [hx, hy, ite_false]
    linarith

/-- The colour of a pair: `0` if it contains `0`, otherwise `1` if it contains `1`, otherwise `2`. -/
def colour (s : Pair) : Fin 3 := if 0 ∈ s.1 then 0 else if 1 ∈ s.1 then 1 else 2

theorem colour_ne : ∀ s t, pairs.Adj s t → colour s ≠ colour t := by decide +kernel

/-- Three pairs from five things are not all disjoint. -/
theorem no_triangle : ∀ x y z, pairs.Adj x y → pairs.Adj y z → ¬ pairs.Adj z x := by decide +kernel

/-- Two different pairs are disjoint from at most one common pair. -/
theorem one_between : ∀ x y, pairs.Adj x y → ∀ z, pairs.Adj y z → x ≠ z →
    ∀ w, pairs.Adj z w → pairs.Adj w x → w = y := by decide +kernel

/-- There is no cycle with fewer than five points. The length of a cycle is the number of its points. -/
theorem five_le {v : Pair} (w : pairs.Walk v v) (hw : w.IsCycle) : 5 ≤ w.length := by
  have three := hw.three_le_length
  have nodup := hw.support_nodup
  match w, three, nodup with
  | .cons a (.cons b (.cons c .nil)), _, _ => exact absurd c (no_triangle _ _ _ a b)
  | .cons (v := y) a (.cons (v := z) b (.cons (v := u) c (.cons d .nil))), _, nodup =>
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons,
      not_or] at nodup
    exact absurd (one_between _ _ a _ b (Ne.symm nodup.2.1.2.1) _ c d).symm nodup.1.2.1
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), _, _ =>
    simp only [Walk.length_cons]
    omega

/-- In the ring with five points, the first and the third point of a closed walk with five steps are
different. -/
theorem ring_walk : ∀ x y, (cycleGraph 5).Adj x y → ∀ z, (cycleGraph 5).Adj y z →
    ∀ u, (cycleGraph 5).Adj z u → ∀ v, (cycleGraph 5).Adj u v → (cycleGraph 5).Adj v x → x ≠ z := by
  decide

/-- Two different pairs with a common element are the first and the third point of a closed walk with
five steps. -/
theorem pairs_walk : ∀ x z, x ≠ z → ¬ pairs.Adj x z → ∃ y, pairs.Adj x y ∧ pairs.Adj y z ∧
    ∃ u, pairs.Adj z u ∧ ∃ v, pairs.Adj u v ∧ pairs.Adj v x := by decide +kernel

/-- There are ten pairs. -/
theorem card_pair : Fintype.card Pair = 10 := by decide +kernel

/-- There is no homomorphism to the ring with five points, because it would be injective. -/
theorem no_hom : IsEmpty (pairs →g cycleGraph 5) := by
  refine ⟨fun f => ?_⟩
  have inj : Function.Injective f := by
    intro x z e
    by_contra ne
    by_cases a : pairs.Adj x z
    · exact (f.map_adj a).ne e
    · obtain ⟨y, xy, yz, u, zu, v, uv, vx⟩ := pairs_walk x z ne a
      exact ring_walk _ _ (f.map_adj xy) _ (f.map_adj yz) _ (f.map_adj zu) _ (f.map_adj uv)
        (f.map_adj vx) e
  have := Fintype.card_le_of_injective f inj
  rw [card_pair, Fintype.card_fin] at this
  omega

/-- The claim `m5`. -/
theorem certificate :
    -- the ring of six points and two separate triangles: all degrees are 2, and no isomorphism
    ((cycleGraph 6).IsRegularOfDegree 2 ∧ twoTriangles.IsRegularOfDegree 2 ∧
      IsEmpty (cycleGraph 6 ≃g twoTriangles)) ∧
    -- notes in a group that fit together
    (∀ (X H : Type*) [Group H] (g : X → X → H), (∀ x y z, g x y * g y z = g x z) →
      ∃ p : X → H, ∀ x y, g x y = (p x)⁻¹ * p y) ∧
    -- real numbers with the sum 0 around each triangle
    (∀ (X : Type*) (a : X → X → ℝ), (∀ x y, x ≠ y → a x y = -a y x) →
      (∀ x y z, x ≠ y → y ≠ z → z ≠ x → a x y + a y z + a z x = 0) →
      ∃ p : X → ℝ, ∀ x y, x ≠ y → a x y = p y - p x) ∧
    -- the ten pairs from five things, joined if they are disjoint
    (Fintype.card Pair = 10 ∧ (∀ s t : Pair, pairs.Adj s t ↔ Disjoint s.1 t.1) ∧
      pairs.Colorable 3 ∧
      (∀ (v : Pair) (w : pairs.Walk v v), w.IsCycle → 5 ≤ w.length) ∧
      IsEmpty (pairs →g cycleGraph 5)) :=
  ⟨⟨by unfold IsRegularOfDegree; decide, two_regular, not_iso⟩,
    fun _ _ _ g h => group_notes g h, fun _ a anti tri => real_notes a anti tri,
    card_pair, fun _ _ => Iff.rfl, ⟨Coloring.mk colour fun {s t} a => colour_ne s t a⟩,
    fun _ w hw => five_le w hw, no_hom⟩

end Arche.Developments.HowFewColours.Claim5
