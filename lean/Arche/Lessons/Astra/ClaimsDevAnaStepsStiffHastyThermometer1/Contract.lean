import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Contract
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Endpoints require only continuity, and solutions are differentiated on the interior. -/
theorem onInterval {D : Set ℝ} (hd : Convex ℝ D) (f : ℝ → E → E) (x w : ℝ → E)
    (hf : ∀ t ∈ D, ∀ a b, ⟪f t a - f t b, a - b⟫ ≤ 0)
    (cx : ContinuousOn x D) (cw : ContinuousOn w D)
    (hx : ∀ t ∈ interior D, HasDerivAt x (f t (x t)) t)
    (hw : ∀ t ∈ interior D, HasDerivAt w (f t (w t)) t) :
    AntitoneOn (fun t => ‖x t - w t‖) D := by
  have sq : AntitoneOn (fun t => ‖x t - w t‖ ^ 2) D := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hd ((cx.sub cw).norm.pow 2)
      (f' := fun t => 2 * ⟪x t - w t, f t (x t) - f t (w t)⟫) ?_ ?_
    · exact fun t ht => ((hx t ht).sub (hw t ht)).norm_sq.hasDerivWithinAt
    · intro t ht
      rw [real_inner_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hf t (interior_subset ht) _ _)
  intro s hs t ht hst
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sq hs ht hst)

theorem certificate (f : ℝ → E → E) (x w : ℝ → E)
    (hf : ∀ t a b, ⟪f t a - f t b, a - b⟫ ≤ 0)
    (hx : ∀ t, HasDerivAt x (f t (x t)) t) (hw : ∀ t, HasDerivAt w (f t (w t)) t) :
    Antitone (fun t => ‖x t - w t‖) := by
  have h := onInterval convex_univ f x w (fun t _ => hf t)
    (fun t _ => (hx t).continuousAt.continuousWithinAt)
    (fun t _ => (hw t).continuousAt.continuousWithinAt)
    (fun t _ => hx t) (fun t _ => hw t)
  exact fun _ _ hst => h (Set.mem_univ _) (Set.mem_univ _) hst

end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Contract
