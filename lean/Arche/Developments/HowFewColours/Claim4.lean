import Arche.Lessons.First.W9Graphs.BadOrder

set_option autoImplicit false

namespace Arche.Developments.HowFewColours.Claim4

/-!
Certificate for the claim `m4` of `dev.comb.graphs.colouring.how-few-colours`, the problem "The order in
which one colours".

The method and the proof are those of the exercise `x.comb.walks.bad-order`. The proof is the one of
the reading: go through the classes of a colouring with `χ(G)` colours, one after another.
-/

open SimpleGraph Arche.Lessons.First.W9Graphs.BadOrder

/-- The claim `m4`. An order is a list in which every vertex stands exactly once. `greedy G l` begins
with no colours, written `0`, and gives each vertex of `l` in turn the least of the colours
`1, 2, 3, …` that no neighbour has so far. -/
theorem certificate :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V), ∃ l : List V, (l.Nodup ∧ ∀ x, x ∈ l) ∧
      -- the colours used are at most the chromatic number
      (∀ x, 1 ≤ greedy G l x ∧ (greedy G l x : ℕ∞) ≤ G.chromaticNumber) ∧
      -- the result is a colouring
      (∀ x y, G.Adj x y → greedy G l x ≠ greedy G l y) ∧
      -- and every order needs at least that many colours, so here exactly that many are used
      (Set.range (greedy G l)).encard = G.chromaticNumber := by
  intro V _ G
  classical
  have := Fintype.ofFinite V
  obtain ⟨l, hl, le, eq⟩ := exists_good_order G
  refine ⟨l, hl, le, fun x y => (greedy_proper G l hl.1).2 x (hl.2 x) y (hl.2 y), ?_⟩
  rw [← eq, used, ← Set.encard_coe_eq_coe_finsetCard]
  simp

end Arche.Developments.HowFewColours.Claim4
