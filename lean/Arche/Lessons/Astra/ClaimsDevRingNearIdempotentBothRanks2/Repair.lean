import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks2.Repair

open Matrix

variable {R : Type*} [CommRing R]

def E (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![4,6;-2,-3]

def W (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  of fun i j => if j = 0 then (E R *ᵥ ![1,0]) i else ((![0,1] : Fin 2 → R) - E R *ᵥ ![0,1]) i

lemma entries : W R = !![4,-6;-2,4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W, E, mulVec, dotProduct, Fin.sum_univ_two]

lemma detW : (W R).det = 4 := by
  rw [entries, det_fin_two]
  simp
  ring

theorem repair_the_basis :
    E ℤ ^ 2 = E ℤ ∧
    E ℤ *ᵥ ![1,0] = ![4,-2] ∧
    ![0,1] - E ℤ *ᵥ ![0,1] = ![-6,4] ∧
    (W ℤ).det = 4 ∧
    (∀ (S : Type*) [CommRing S], IsUnit (2 : S) →
      IsUnit (W S) ∧ E S * W S = W S * !![1,0;0,0]) := by
  refine ⟨?_, ?_, ?_, detW, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · intro S _ h
    constructor
    · rw [Matrix.isUnit_iff_isUnit_det, detW, show (4 : S) = 2 * 2 by ring]
      exact h.mul h
    · rw [entries]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks2.Repair
