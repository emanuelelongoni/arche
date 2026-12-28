import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Polys

open Polynomial

noncomputable def evenPart (f : ℚ[X]) := C (1/2 : ℚ) * (f + f.comp (-X))
noncomputable def oddPart (f : ℚ[X]) := C (1/2 : ℚ) * (f - f.comp (-X))

/-- The identities are equalities in ℚ[X], so they also hold on evaluation
at points of any extension field. -/
theorem without_calculating (f : ℚ[X]) :
    ((evenPart f).comp (-X) = evenPart f ∧
      (f.comp (X + 1) + f.comp (X - 1) = X^2 →
        (evenPart f).comp (X + 1) + (evenPart f).comp (X - 1) = X^2)) ∧
    ((oddPart f).comp (-X) = -oddPart f ∧
      (f.comp (X + 1) + f.comp (X - 1) = X^3 →
        (oddPart f).comp (X + 1) + (oddPart f).comp (X - 1) = X^3)) := by
  have reflect (x : ℚ) : -(x+1) = -x-1 ∧ -(x-1) = -x+1 := by constructor <;> ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · apply Polynomial.funext
    intro x
    simp [evenPart, eval_comp, add_comm]
  · intro h
    apply Polynomial.funext
    intro x
    have a := congrArg (eval x) h
    have b := congrArg (eval (-x)) h
    simp [evenPart, eval_comp, (reflect x).1, (reflect x).2] at a b ⊢
    linarith
  · apply Polynomial.funext
    intro x
    simp [oddPart, eval_comp]
    ring
  · intro h
    apply Polynomial.funext
    intro x
    have a := congrArg (eval x) h
    have b := congrArg (eval (-x)) h
    simp [oddPart, eval_comp, (reflect x).1, (reflect x).2] at a b ⊢
    linarith

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Polys
