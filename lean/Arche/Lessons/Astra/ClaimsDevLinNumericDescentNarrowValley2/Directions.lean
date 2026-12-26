import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Directions
open Matrix

def conjugate (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2 → ℝ) :=
  p ⬝ᵥ (A *ᵥ q) = 0

theorem find_conjugate (t s : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]
    A *ᵥ ![1,1] = ![1,4] ∧ B *ᵥ ![1,0] = ![2,1] ∧
    ![t,1] ⬝ᵥ (A *ᵥ ![1,1]) = t + 4 ∧ ![1,s] ⬝ᵥ (B *ᵥ ![1,0]) = 2 + s ∧
    (conjugate A ![t,1] ![1,1] ↔ t = -4) ∧ (conjugate B ![1,s] ![1,0] ↔ s = -2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  all_goals norm_num [conjugate, mulVec, dotProduct, Fin.sum_univ_two]
  all_goals constructor <;> intro <;> linarith

end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Directions
