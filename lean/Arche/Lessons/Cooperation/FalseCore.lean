import Arche.Lessons.Cooperation.ConvexGames

open Finset
namespace Arche.Lessons.Cooperation.FalseCore
open Voting.Shapley (Game)
open Arche.Lessons.Cooperation.Core ConvexGames

/-- Three players; a group with at least two members takes everything. -/
noncomputable def majority : Game (Fin 3) := ⟨fun S => if 2 ≤ #S then 1 else 0, by simp⟩

-- Of two disjoint groups at most one has two members, and then the union has as many or more.
lemma joining (S T : Finset (Fin 3)) (d : Disjoint S T) :
    majority.v S + majority.v T ≤ majority.v (S ∪ T) := by
  have u := card_union_of_disjoint d
  have t := card_le_univ (S ∪ T)
  rw [Fintype.card_fin] at t
  simp only [majority]
  by_cases a : 2 ≤ #S
  · rw [ite_eq_left a, ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  · by_cases b : 2 ≤ #T
    · rw [ite_eq_right a, ite_eq_left b, ite_eq_left (by omega)]; norm_num
    · rw [ite_eq_right a, ite_eq_right b]; split <;> norm_num

lemma empty_core : ¬ (core majority).Nonempty := by
  rintro ⟨x, total, h⟩
  have a := h {0, 1}
  have b := h {0, 2}
  have c := h {1, 2}
  simp [majority] at a b c
  simp [majority, Fin.sum_univ_three] at total
  linarith

/-- The balanced family with the weight 1/2 on the three pairs, and the failure of convexity. -/
theorem obstacle :
    let w : Team (Fin 3) → ℝ := fun S => if #S.val = 2 then 1 / 2 else 0
    Balanced w ∧ ∑ S, w S * majority.v S = 3 / 2 ∧ majority.v univ = 1 ∧
      majority.v ({0, 1} ∪ {1, 2}) + majority.v ({0, 1} ∩ {1, 2}) = 1 ∧
      majority.v {0, 1} + majority.v {1, 2} = 2 ∧ ¬ IsConvex majority := by
  intro w
  have two : #{S : Team (Fin 3) | #S.val = 2} = 3 := by decide
  have at_player : ∀ i : Fin 3, #{S : Team (Fin 3) | i ∈ S.val ∧ #S.val = 2} = 2 := by decide
  have x : majority.v ({0, 1} ∪ {1, 2}) + majority.v ({0, 1} ∩ {1, 2}) = 1 := by
    have a : #(({0, 1} : Finset (Fin 3)) ∪ {1, 2}) = 3 := by decide
    have b : #(({0, 1} : Finset (Fin 3)) ∩ {1, 2}) = 1 := by decide
    simp only [majority, a, b]; norm_num
  have y : majority.v {0, 1} + majority.v {1, 2} = 2 := by
    simp [majority]; norm_num
  refine ⟨⟨fun S => ?_, fun i => ?_⟩, ?_, by simp [majority], x, y, fun h => ?_⟩
  · unfold w; split <;> norm_num
  · unfold w
    rw [← sum_filter, filter_filter, sum_const, at_player]; norm_num
  · have e (S : Team (Fin 3)) : w S * majority.v S = if #S.val = 2 then 1 / 2 else 0 := by
      unfold w
      by_cases c : #S.val = 2 <;> simp [majority, c]
    simp_rw [e]
    rw [← sum_filter, sum_const, two]; norm_num
  · have := h {0, 1} {1, 2}
    linarith

/-- comb.cooperation.false-core.witness: it is not true that the core is nonempty whenever two
disjoint groups never lose by joining. -/
theorem refuted : ¬ ∀ (N : Type) [Fintype N] [DecidableEq N] [Nonempty N] (g : Game N),
    (∀ S T : Finset N, Disjoint S T → g.v S + g.v T ≤ g.v (S ∪ T)) → (core g).Nonempty :=
  fun h => empty_core (h (Fin 3) majority joining)

end Arche.Lessons.Cooperation.FalseCore
