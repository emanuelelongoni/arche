import Arche.Lessons.Graphs.Bipartite
import Arche.Lessons.Graphs.Mycielski

/-!
# The pentagon needs three colours

Its largest cliques have two vertices, so the chromatic number is not the largest number of vertices
of a clique.
-/

namespace Arche.Lessons.First.W9Graphs.CliqueClaim

open Finset SimpleGraph

/-- The refuted claim: the chromatic number is the largest number of vertices of a clique. -/
def Claim : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.chromaticNumber = G.cliqueNum

/-- The claim in other words: a graph that needs `q` colours has `q` vertices of which any two are
neighbours. -/
def ClaimInOtherWords : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (q : ℕ), G.chromaticNumber = q →
    ∃ s : Finset V, #s = q ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y

/-- The cycle with five vertices. -/
abbrev C5 : SimpleGraph (Fin 5) := cycleGraph 5

/-- There is no triangle. -/
theorem no_triangle : ∀ x y z : Fin 5, C5.Adj x y → C5.Adj y z → ¬ C5.Adj x z := by decide

/-- A clique has at most two vertices. -/
theorem clique_card_le {s : Finset (Fin 5)} (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → C5.Adj x y) :
    #s ≤ 2 := by
  by_contra h
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp (not_le.mp h)
  exact no_triangle x y z (hs x hx y hy xy) (hs y hy z hz yz) (hs x hx z hz xz)

/-- The largest cliques are the edges, with two vertices. -/
theorem cliqueNum_eq : C5.cliqueNum = 2 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := C5.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    exact clique_card_le fun x hx y hy ne => hs.isClique hx hy ne
  · have edge : C5.IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [coe_pair, isClique_pair]
      exact fun _ => by decide
    exact edge.card_le_cliqueNum

/-- Two colours are not enough, because the cycle itself has the odd length five. -/
theorem not_two : ¬ C5.Colorable 2 := by
  rintro ⟨c⟩
  have noOdd := Graphs.Bipartite.coloring.mp
    ⟨fun x => decide (c x = 0), fun x y h e => c.valid h (by
      have := decide_eq_decide.mp e
      omega)⟩
  have := noOdd 0 (cycleGraph.cycle 2) cycleGraph.isCycle_cycle
  rw [cycleGraph.length_cycle] at this
  exact absurd this (by decide)

/-- Three colours are enough: `1, 2, 1, 2, 3`. -/
theorem three : C5.Colorable 3 :=
  ⟨Coloring.mk ![0, 1, 0, 1, 2] fun {x y} h => by revert x y; decide⟩

/-- So the chromatic number is `3`. -/
theorem chromaticNumber_eq : C5.chromaticNumber = 3 :=
  chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨three, not_two⟩

/-- Every part of the pentagon with fewer vertices can be coloured with two colours. After a missing
vertex `v` the colours alternate. -/
theorem part_two (P : C5.Subgraph) (hP : P.verts ≠ Set.univ) : P.coe.Colorable 2 := by
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp hP
  have alternate : ∀ v x y : Fin 5, x ≠ v → y ≠ v → C5.Adj x y →
      (![0, 0, 1, 0, 1] (x - v) : Fin 2) ≠ ![0, 0, 1, 0, 1] (y - v) := by decide
  refine ⟨Coloring.mk (fun x => ![0, 0, 1, 0, 1] (x.1 - v)) fun {x y} h => ?_⟩
  exact alternate v x y (fun e => hv (e ▸ x.2)) (fun e => hv (e ▸ y.2)) (P.adj_sub h)

/-- comb.walks.false-clique.witness. The claim is false in both forms, by the pentagon, in which
the largest cliques have `2` vertices and the chromatic number is `3`. Every part with fewer
vertices needs at most two colours. There are graphs without a triangle that need any given number
of colours. -/
theorem false_clique :
    ¬ Claim ∧ ¬ ClaimInOtherWords ∧
    C5.cliqueNum = 2 ∧ C5.chromaticNumber = 3 ∧
    (∀ P : C5.Subgraph, P.verts ≠ Set.univ → P.coe.Colorable 2) ∧
    (∀ q : ℕ, 1 ≤ q → ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj x z) ∧ H.chromaticNumber = q) := by
  refine ⟨fun h => ?_, fun h => ?_, cliqueNum_eq, chromaticNumber_eq, part_two, fun q hq => ?_⟩
  · have := h _ C5
    rw [chromaticNumber_eq, cliqueNum_eq] at this
    exact absurd this (by decide)
  · obtain ⟨s, hs, all⟩ := h _ C5 3 chromaticNumber_eq
    have := clique_card_le all
    omega
  · obtain ⟨W, i, H, t, e⟩ := Graphs.Mycielski.every q hq
    refine ⟨W, i, H, fun x y z a b c => ?_, ?_⟩
    · exact t x y z a b c
    · rw [← e, ENat.natCast_toNat]
      exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, H.colorable_chromaticNumber_of_fintype⟩

end Arche.Lessons.First.W9Graphs.CliqueClaim
