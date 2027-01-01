import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Shared

open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ
def Scalar (M : Mat) := ∃ c : ℚ, M = c • (1 : Mat)
def companion (M : Mat) : Mat := !![0,-M.det; 1,M.trace]
example : ¬ Scalar !![(0:ℚ),1;0,0] := by
  rintro ⟨c,h⟩
  have := congrFun (congrFun h 0) 1
  simp at this

end Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Shared
