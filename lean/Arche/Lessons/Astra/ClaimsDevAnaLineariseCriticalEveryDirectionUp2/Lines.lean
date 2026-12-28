import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Lines

noncomputable def f (x y : ℝ) := (y-x^2)*(y-3*x^2)

theorem three :
    IsLeast {x : ℝ | 0 < x ∧ f x (0.3*x) = 0} (1/10) ∧
    (∀ x : ℝ, 0 < x → x < 1/10 → 0 < f x (0.3*x)) ∧
    (∀ x : ℝ, f x (2*x^2) = -1*x^4) ∧ (∀ x : ℝ, f x 0 = 3*x^4) := by
  have pos (x : ℝ) (hx : 0 < x) (hy : x < 1/10) : 0 < f x (0.3*x) := by
    unfold f
    apply mul_pos <;> nlinarith
  refine ⟨⟨by norm_num [f], ?_⟩,pos,by intro x; unfold f; ring,by intro x; unfold f; ring⟩
  intro x hx
  exact le_of_not_gt (fun lt => (pos x hx.1 lt).ne hx.2.symm)

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Lines
