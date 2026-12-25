import Arche.Lessons.Heights.Misprint
import Arche.Lessons.Heights.Tree

set_option autoImplicit false

namespace Arche.Developments.WhichSignIsWrong.Claim4

open Arche.Lessons.Heights Arche.Lessons.Heights.Basic Arche.Lessons.Heights.Misprint

/-!
Certificate for the claim `m4` of `dev.comb.heights.loops.which-sign-is-wrong`, stated in the section
"How many round trips must one test?".

`hut` is the graph of the villages `A, B, C, D`, which are `0, 1, 2, 3`, and the hut `M`, which is
`4`. `triangle i` is the closed walk from the village `i` to the next one, to the hut, and back.
-/

/-- Every village is a neighbour of the hut, so the graph is connected. -/
theorem connected : hut.Connected := by
  have h : ∀ x, hut.Reachable 4 x := by
    intro x
    by_cases hx : x = 4
    · rw [hx]
    · exact SimpleGraph.Adj.reachable ((by decide : ∀ x, x ≠ 4 → hut.Adj 4 x) x hx)
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

theorem edges : Nat.card hut.edgeSet = 8 := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact size.2.1

/-- The claim `m4`: the numbers of vertices and edges; four sums of `0` are enough; and whichever
three closed walks one takes, some differences have the sum `0` along them and do not come from
heights, in every abelian group with more than one element. -/
theorem certificate :
    (Nat.card (Fin 5) = 5 ∧ Nat.card hut.edgeSet = 8) ∧
    (∀ (A : Type*) [AddCommGroup A] (d : Fin 5 → Fin 5 → A), IsDiff hut d →
      (∀ i, sum d (triangle i) = 0) → FromHeights hut d) ∧
    (∀ (A : Type*) [AddCommGroup A] [Nontrivial A] (o : Fin 3 → Fin 5)
      (W : ∀ j, hut.Walk (o j) (o j)),
      ∃ d : Fin 5 → Fin 5 → A, IsDiff hut d ∧ (∀ j, sum d (W j) = 0) ∧ ¬ FromHeights hut d) := by
  refine ⟨⟨Nat.card_fin 5, edges⟩, fun A _ d hd H => ?_, fun A _ _ o W => ?_⟩
  · obtain ⟨h, hh⟩ := (enough fun i => d (ends i).1 (ends i).2).2 fun i => by
      rw [tests, ← sum_congr (eq_signs hd), H i]
    exact ⟨h, fun x y e => (eq_signs hd x y e).trans (hh x y e)⟩
  · exact Tree.fewer hut connected A (by rw [edges, Nat.card_fin]; norm_num) o W

end Arche.Developments.WhichSignIsWrong.Claim4
