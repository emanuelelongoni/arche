import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Swing
open Real

noncomputable def damped (t : ℝ) := t * exp (-t)

theorem certificate :
    (∀ t : ℝ, HasDerivAt sin (cos t) t ∧ HasDerivAt (deriv sin) (-sin t) t ∧
      deriv (deriv sin) t + sin t = 0) ∧ sin 0 = 0 ∧ deriv sin 0 = 1 ∧
    (∀ t : ℝ, HasDerivAt damped ((1-t)*exp (-t)) t ∧
      HasDerivAt (deriv damped) ((t-2)*exp (-t)) t ∧
      deriv (deriv damped) t + 2 * deriv damped t + damped t = 0) ∧
    damped 0 = 0 ∧ deriv damped 0 = 1 := by
  have d (t : ℝ) : HasDerivAt damped ((1-t)*exp (-t)) t := by
    convert! (hasDerivAt_id' t).mul (hasDerivAt_id' t).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have e : deriv damped = fun t => (1-t)*exp (-t) := funext fun t => (d t).deriv
  refine ⟨fun t => ⟨hasDerivAt_sin t,by rw [Real.deriv_sin]; exact hasDerivAt_cos t,by simp⟩,
    sin_zero,by simp,fun t => ?_,by simp [damped],by simp [e]⟩
  have dd : HasDerivAt (deriv damped) ((t-2)*exp (-t)) t := by
    rw [e]
    convert! ((hasDerivAt_id' t).const_sub 1).mul (hasDerivAt_id' t).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  refine ⟨d t,dd,?_⟩
  rw [dd.deriv,e,damped]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Swing
