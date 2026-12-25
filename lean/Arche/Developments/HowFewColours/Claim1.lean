import Arche.Lessons.First.W9Graphs.BadOrder
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option autoImplicit false

namespace Arche.Developments.HowFewColours.Claim1

/-!
Certificate for the claim `m1` of `dev.comb.graphs.colouring.how-few-colours`, stated in the opening,
in "Two hours" and in "From below and from above".

The points `1, …, 5` of the ring are `0, …, 4` here, and the points `1, …, 4` of the path are
`0, …, 3`. The colours are `1, 2, 3, …`. The method of the least free colour is `BadOrder.greedy`;
there the value `0` means that a point has no colour so far.
-/

open SimpleGraph Arche.Lessons.First.W9Graphs.BadOrder

/-- The ring with five points. -/
abbrev ring : SimpleGraph (Fin 5) := cycleGraph 5

/-- The path with four points. -/
abbrev path : SimpleGraph (Fin 4) := pathGraph 4

/-- The colours `1, 2, 1, 2, 3`. -/
def hours : Fin 5 → ℕ := ![1, 2, 1, 2, 3]

/-- The least free colour is `m` if `m` is free and every smaller colour is taken by a neighbour. -/
theorem leastFree_eq {V : Type*} {G : SimpleGraph V} {c : V → ℕ} {x : V} {m : ℕ} (h1 : 1 ≤ m)
    (free : ∀ y, G.Adj x y → c y ≠ m) (taken : ∀ k, 1 ≤ k → k < m → ∃ y, G.Adj x y ∧ c y = k) :
    leastFree G c x = m := by
  refine le_antisymm (leastFree_le h1 free) (le_csInf ⟨m, h1, free⟩ ?_)
  rintro k ⟨hk, hf⟩
  by_contra lt
  obtain ⟨y, a, e⟩ := taken k hk (by omega)
  exact hf y a e

/-- The colours in the order `1, 4, 2, 3`. -/
theorem greedy_path : greedy path [0, 3, 1, 2] = ![1, 2, 3, 1] := by
  have s1 : step path (fun _ => 0) 0 = ![1, 0, 0, 0] := by
    have : leastFree path (fun _ => 0) 0 = 1 :=
      leastFree_eq le_rfl (by simp) (by omega)
    funext i
    fin_cases i <;> simp [step, this]
  have s2 : step path ![1, 0, 0, 0] 3 = ![1, 0, 0, 1] := by
    have : leastFree path ![1, 0, 0, 0] 3 = 1 := by
      refine leastFree_eq le_rfl ?_ (by omega)
      simp only [pathGraph_adj]
      decide
    funext i
    fin_cases i <;> simp [step, this]
  have s3 : step path ![1, 0, 0, 1] 1 = ![1, 2, 0, 1] := by
    have : leastFree path ![1, 0, 0, 1] 1 = 2 := by
      refine leastFree_eq (by omega) ?_ fun k h1 h2 => ⟨0, by simp [pathGraph_adj], ?_⟩
      · simp only [pathGraph_adj]
        decide
      · simp; omega
    funext i
    fin_cases i <;> simp [step, this]
  have s4 : step path ![1, 2, 0, 1] 2 = ![1, 2, 3, 1] := by
    have : leastFree path ![1, 2, 0, 1] 2 = 3 := by
      refine leastFree_eq (by omega) ?_ fun k h1 h2 => ?_
      · simp only [pathGraph_adj]
        decide
      · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
        · exact ⟨3, by simp [pathGraph_adj], rfl⟩
        · exact ⟨1, by simp [pathGraph_adj], rfl⟩
    funext i
    fin_cases i <;> simp [step, this]
  simp only [greedy, List.foldl_cons, List.foldl_nil, s1, s2, s3, s4]

/-- The claim `m1`. -/
theorem certificate :
    -- the ring has no colouring with two colours
    ¬ ring.Colorable 2 ∧
    -- 1, 2, 1, 2, 3 is a colouring, and its colours are 1, 2 and 3
    ((∀ x y, ring.Adj x y → hours x ≠ hours y) ∧ Set.range hours = {1, 2, 3}) ∧
    -- without any one of its points two colours are enough
    (∀ v : Fin 5, (ring.induce {x | x ≠ v}).Colorable 2) ∧
    -- no three points are neighbours of each other
    (¬ ∃ x y z, ring.Adj x y ∧ ring.Adj y z ∧ ring.Adj x z) ∧
    -- a set of points of which no two are neighbours has at most two elements, and two do occur
    ((∀ s : Finset (Fin 5), (∀ x ∈ s, ∀ y ∈ s, ¬ ring.Adj x y) → s.card ≤ 2) ∧
      ∃ s : Finset (Fin 5), (∀ x ∈ s, ∀ y ∈ s, ¬ ring.Adj x y) ∧ s.card = 2) ∧
    -- the path in the order 1, 4, 2, 3, always with the least free colour: the points 1, 2, 3, 4 get
    -- the colours 1, 2, 3, 1, although two colours are enough
    (IsOrder [(0 : Fin 4), 3, 1, 2] ∧ greedy path [0, 3, 1, 2] = ![1, 2, 3, 1] ∧
      path.Colorable 2) := by
  refine ⟨fun h => ?_, ⟨by decide, ?_⟩, fun v => ?_, by decide, ⟨by decide, {0, 2}, by decide⟩,
    ⟨by decide, by decide⟩, greedy_path, IsBipartite.pathGraph 4⟩
  · have := h.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd 5 (by omega) (by decide)] at this
    exact absurd this (by decide)
  · ext n
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ, hours]
    simp
    omega
  · -- after `v` the colours alternate
    have key : ∀ v x y : Fin 5, x ≠ v → y ≠ v → ring.Adj x y →
        (⟨(x - v).val % 2, by omega⟩ : Fin 2) ≠ ⟨(y - v).val % 2, by omega⟩ := by decide
    exact ⟨Coloring.mk (fun x => ⟨(x.1 - v).val % 2, by omega⟩)
      fun {x y} a => key v x.1 y.1 x.2 y.2 a⟩

end Arche.Developments.HowFewColours.Claim1
