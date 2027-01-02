import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseDerivativeStepThatVanished1.Inverse

theorem certificate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (g : F → E) (a : E)
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a))
    (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) :
    (fderiv ℝ g (f a)).comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ f a).comp (fderiv ℝ g (f a)) = ContinuousLinearMap.id ℝ F := by
  constructor
  · have e := hg.hasFDerivAt.comp a hf.hasFDerivAt
    rw [show g ∘ f = id from funext left] at e
    exact e.unique (hasFDerivAt_id _)
  · have hf' : HasFDerivAt f (fderiv ℝ f a) (g (f a)) := by rw [left]; exact hf.hasFDerivAt
    have e := hf'.comp (f a) hg.hasFDerivAt
    rw [show f ∘ g = id from funext right] at e
    exact e.unique (hasFDerivAt_id _)

end Arche.Lessons.Astra.ClaimsDevAnaLineariseDerivativeStepThatVanished1.Inverse
