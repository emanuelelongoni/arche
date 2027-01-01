import Arche.Developments.Stages.Claim1

namespace Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Split
open Arche.Developments.Stages.Claim1 Real

private lemma join (a b : ℂ) (l m : List ℂ) :
    way (a :: (l ++ b :: m)) = way (a :: (l ++ [b])) + way (b :: m) := by
  induction l generalizing a with
  | nil => simp [way]
  | cons c l ih =>
    simp only [List.cons_append, way, ih, add_assoc]

theorem split (l m : List ℝ) :
    closedWay ((0 :: (l ++ π :: m)).map fun t => (Circle.exp t : ℂ)) =
    way ((0 :: (l ++ [π])).map fun t => (Circle.exp t : ℂ)) +
    way ((π :: (m ++ [2 * π])).map fun t => (Circle.exp t : ℂ)) := by
  simp only [List.map_cons, List.map_append, List.map_nil, closedWay, List.cons_append,
    List.append_assoc, Circle.exp_two_pi, Circle.exp_zero]
  exact join _ _ _ _

theorem lower (m : List ℝ) (hs : m.Pairwise (· ≤ ·)) (hm : ∀ x ∈ m, π < x ∧ x < 2 * π) :
    way ((π :: (m ++ [2 * π])).map fun t => (Circle.exp t : ℂ)) ≤ π := by
  refine (way_le (2*π) (m ++ [2*π]) π ?_ ?_).trans (by linarith)
  · rw [← List.cons_append, List.pairwise_append]
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hm x hx).1.le, hs⟩,by simp,fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]
    rcases List.mem_cons.mp hx with rfl | h
    · linarith [Real.pi_pos]
    · exact (hm x h).2.le
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · linarith [Real.pi_pos]
    rcases List.mem_append.mp h with h|h
    · exact (hm x h).2.le
    · exact (List.mem_singleton.mp h).le

end Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Split
