import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Parabolas
open Filter Topology

noncomputable def f (x y : ℝ) := (y - x^2)*(y-2*x^2)

theorem lines :
    (∀ m x : ℝ, m ≠ 0 → 0 < |x| → |x| < |m|/2 → 0 < f x (m*x)) ∧
    (∀ x, f x 0 = 2*x^4) ∧ (∀ y, f 0 y = y^2) ∧
    (∀ x, f x (3*x^2/2) = -x^4/4) := by
  refine ⟨?_,fun x => by unfold f; ring,fun y => by unfold f; ring,fun x => by unfold f; ring⟩
  intro m x hm hx h
  rw [show f x (m*x) = x^2 * ((m-x)*(m-2*x)) by unfold f; ring]
  apply mul_pos (sq_pos_of_ne_zero (abs_pos.mp hx))
  rcases lt_or_gt_of_ne hm with a|a
  · rw [abs_of_neg a] at h
    exact mul_pos_of_neg_of_neg (by linarith [neg_le_abs x]) (by linarith [neg_le_abs x])
  · rw [abs_of_pos a] at h
    exact mul_pos (by linarith [le_abs_self x]) (by linarith [le_abs_self x])

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Parabolas
