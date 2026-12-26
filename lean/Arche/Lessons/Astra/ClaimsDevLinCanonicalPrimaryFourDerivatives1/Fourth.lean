import Arche.Lessons.Next.LinCanonical.Derivatives

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Fourth
open Arche.Lessons.Next.LinCanonical.Derivatives
open Real

theorem certificate (y : ℝ → ℝ) :
    (Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
    Differentiable ℝ (deriv (deriv y)) ∧ Differentiable ℝ (deriv (deriv (deriv y))) ∧
    deriv (deriv (deriv (deriv y))) = y) ↔
    ∃ a b c d : ℝ, y = fun x => a * exp x + b * exp (-x) + c * cos x + d * sin x := by
  constructor
  · exact fun h => comb_surj (y := y) h
  · rintro ⟨a,b,c,d,rfl⟩
    exact comb_mem a b c d

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Fourth
