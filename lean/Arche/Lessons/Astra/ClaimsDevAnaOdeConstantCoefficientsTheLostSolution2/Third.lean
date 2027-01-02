import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution2.Third
open Real
noncomputable section

def Sol (f : ℝ → ℝ) := ContDiff ℝ 3 f ∧
  ∀ x, deriv (deriv (deriv f)) x - 3 * deriv (deriv f) x = 0

def F (a b c d e : ℝ) : ℝ → ℝ := fun t => a + b*t + c*t^2 + (d+e*t)*Real.exp (3*t)

lemma step (a b c d e : ℝ) :
    deriv (F a b c d e) = F b (2*c) 0 (e+3*d) (3*e) := by
  funext t
  have h := hasDerivAt_id' t
  have r := (((hasDerivAt_const t a).add (h.const_mul b)).add ((h.pow 2).const_mul c)).add
    (((hasDerivAt_const t d).add (h.const_mul e)).mul (h.const_mul 3).exp)
  unfold F
  refine r.deriv.trans ?_
  simp only [Pi.add_apply]
  ring

lemma test (a b c d e : ℝ) : Sol (F a b c d e) ↔
    ∀ t : ℝ, 9*e*Real.exp (3*t)-6*c = 0 := by
  unfold Sol
  rw [and_iff_right (show ContDiff ℝ 3 (F a b c d e) by unfold F; fun_prop)]
  simp only [step]
  apply forall_congr'
  intro t
  unfold F
  ring_nf

theorem third_order :
    Sol (fun t => 5-2*t) ∧ Sol (fun t => Real.exp (3*t)) ∧
    ¬ Sol (fun t => t*Real.exp (3*t)) ∧ Sol (fun t => t+Real.exp (3*t)) ∧
    ¬ Sol (fun t => t^2) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show (fun t : ℝ => 5-2*t) = F 5 (-2) 0 0 0 by funext t; unfold F; ring, test]
    simp
  · rw [show (fun t : ℝ => Real.exp (3*t)) = F 0 0 0 1 0 by funext t; unfold F; ring, test]
    simp
  · rw [show (fun t : ℝ => t*Real.exp (3*t)) = F 0 0 0 0 1 by funext t; unfold F; ring, test]
    intro h; have := h 0; norm_num at this
  · rw [show (fun t : ℝ => t+Real.exp (3*t)) = F 0 1 0 1 0 by funext t; unfold F; ring, test]
    simp
  · rw [show (fun t : ℝ => t^2) = F 0 0 1 0 0 by funext t; unfold F; ring, test]
    intro h; have := h 0; norm_num at this
end
end Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution2.Third
