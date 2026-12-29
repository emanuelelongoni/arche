import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Scale
def heat (u : ℝ → ℝ → ℝ) := ∀ (x t : ℝ), 0 < t →
  DifferentiableAt ℝ (u x) t ∧ DifferentiableAt ℝ (fun y => u y t) x ∧
  DifferentiableAt ℝ (deriv (fun y => u y t)) x ∧
  deriv (u x) t = deriv (deriv (fun y => u y t)) x

theorem certificate (u : ℝ → ℝ → ℝ) (e : heat u) {k : ℝ} (hk : 0 < k) :
    heat (fun x t => u (k*x) (k^2*t)) := by
  intro x t ht
  have pos : 0 < k^2*t := by positivity
  obtain ⟨dt,_,dxx,eq⟩ := e (k*x) _ pos
  let f := fun y => u y (k^2*t)
  have dx (y : ℝ) : HasDerivAt (fun z => f (k*z)) (deriv f (k*y) * k) y := by
    have d : DifferentiableAt ℝ f (k*y) := (e _ _ pos).2.1
    simpa [Function.comp_def] using d.hasDerivAt.comp y ((hasDerivAt_id' y).const_mul k)
  have T := dt.hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (k^2))
  have X := (dxx.hasDerivAt.comp x ((hasDerivAt_id' x).const_mul k)).mul_const k
  have XX : HasDerivAt (deriv (fun z => f (k*z))) (deriv (deriv f) (k*x)*k*k) x := by
    rw [show deriv (fun z => f (k*z)) = _ from funext (fun y => (dx y).deriv)]
    simpa [Function.comp_def,f] using X
  refine ⟨T.differentiableAt,(dx x).differentiableAt,XX.differentiableAt,T.deriv.trans ?_⟩
  exact Eq.trans (by unfold f; rw [eq, mul_one,sq,← mul_assoc]) XX.deriv.symm
end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Scale
