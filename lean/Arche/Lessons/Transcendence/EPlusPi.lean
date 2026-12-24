import Mathlib
import Arche.Lessons.Transcendence.ETranscendental

namespace Arche.Lessons.Transcendence.EPlusPi
open Polynomial Real

/-- x.nt.transc.e-plus-pi.solution. Descend the quadratic relation through the
field of real algebraic numbers. -/
theorem sumOrProduct : Transcendental ℚ (exp 1 + π) ∨ Transcendental ℚ (exp 1 * π) := by
  by_contra! h
  have hs : IsAlgebraic ℚ (exp 1 + π) := by simpa [Transcendental] using h.1
  have hp : IsAlgebraic ℚ (exp 1 * π) := by simpa [Transcendental] using h.2
  let K := algebraicClosure ℚ ℝ
  let s : K := ⟨_, mem_algebraicClosure_iff.mpr hs⟩
  let p : K := ⟨_, mem_algebraicClosure_iff.mpr hp⟩
  let q : K[X] := X^2 - C s * X + C p
  have hn : q ≠ 0 := by
    intro he
    have := congrArg (fun u : K[X] => u.coeff 2) he
    simp [q] at this
  have hroot : aeval (exp 1) q = 0 := by
    simp only [q, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C]
    change exp 1 ^ 2 - (exp 1 + π) * exp 1 + exp 1 * π = 0
    ring
  have he : IsAlgebraic K (exp 1) := ⟨q, hn, hroot⟩
  exact ETranscendental.transcendentalE ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr (he.restrictScalars ℚ))

end Arche.Lessons.Transcendence.EPlusPi
