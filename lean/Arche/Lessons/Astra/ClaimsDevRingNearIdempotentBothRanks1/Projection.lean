import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks1.Projection

open Matrix
abbrev R := Zsqrtd (-5)
def s : R := ⟨0,1⟩
def E : Matrix (Fin 2) (Fin 2) R := !![-2, 1-s; -1-s, 3]
def w₁ : Fin 2 → R := ![1-s,3]
def w₂ : Fin 2 → R := ![3,1+s]

theorem projection :
    s ^ 2 = -5 ∧ E ^ 2 = E ∧ E *ᵥ w₁ = w₁ ∧ E *ᵥ w₂ = 0 ∧
      (Matrix.of ![w₁,w₂])ᵀ.det = -3 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> decide
  · funext i
    fin_cases i <;> decide
  · funext i
    fin_cases i <;> decide
  · rw [Matrix.det_fin_two]
    decide

end Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks1.Projection
