import Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles
import Mathlib

/-! Count Hamilton cycles by undirected edge sets, with or without a prescribed edge. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Shared

open Arche.Lessons.Astra.CombCorridorsHardQuestions3.Cycles

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Cubic := ∀ w, Nat.card (G.neighborSet w) = 3

def cycles : Finset (Finset (Sym2 V)) :=
  Finset.univ.image (edgeSet (k := Fintype.card V - 3) (G := G))

abbrev through (u v : V) := cyclesThrough (Fintype.card V - 3) G u v

lemma neighbors (cub : Cubic G) (u : V) : (G.neighborFinset u).card = 3 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card, cub u]

lemma parity (cub : Cubic G) {u v : V} (huv : G.Adj u v) : Even (through G u v).card := by
  have large := G.degree_lt_card_verts u
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, cub u] at large
  apply even_hamiltonCyclesThrough G u v huv large.le
  intro w _ _
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, cub w]
  exact ⟨1,rfl⟩

end Arche.Lessons.Astra.ClaimsDevCombCorridorsLongTheSecondRound2.Shared
