import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Curl
noncomputable section
def curl (P Q : ℝ → ℝ → ℝ) (x y : ℝ) :=
  deriv (fun u => Q u y) x - deriv (P x) y

theorem certificate (x y : ℝ) :
    curl (fun a b => 2*a*b) (fun a _ => a^2) x y = 0 ∧
    curl (fun _ b => -2*b) (fun a _ => 3*a) x y = 5 ∧
    curl (fun _ b => b) (fun a _ => -a) x y = -2 ∧
    HasDerivAt (fun u => u^2*y) (2*x*y) x ∧
    HasDerivAt (fun v => x^2*v) (x^2) y := by
  have dx := (hasDerivAt_id' x).pow 2
  have dy := (hasDerivAt_id' y).const_mul (2*x)
  have d3 := (hasDerivAt_id' x).const_mul (3:ℝ)
  have dn := (hasDerivAt_id' y).const_mul (-2:ℝ)
  unfold curl
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · erw [dx.deriv,dy.deriv]
    norm_num
  · erw [d3.deriv,dn.deriv]
    norm_num
  · erw [(hasDerivAt_id' x).neg.deriv,(hasDerivAt_id' y).deriv]
    norm_num
  · simpa using dx.mul_const y
  · simpa using (hasDerivAt_id' y).const_mul (x^2)
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake2.Curl
