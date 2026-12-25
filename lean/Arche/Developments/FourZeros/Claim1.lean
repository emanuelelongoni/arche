import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FourZeros.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.annihilate.own.four-zeros`, stated in the opening and in
the section "What one can do with it".
-/

/-- The matrix `(1 2; 3 4)` of the page, over the rational numbers. -/
def A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 4]

/-- For every 2 by 2 matrix over a commutative ring, `M² - (tr M) M + (det M) I = 0`. -/
theorem four_zeros {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

/-- For `A = (1 2; 3 4)` we have `A² - 5A - 2I = 0`, and `(1/2)(A - 5I)` is the inverse of `A`, on
both sides. For every 2 by 2 matrix over a commutative ring `M² - (tr M) M + (det M) I = 0`. -/
theorem certificate :
    (A ^ 2 - (5 : ℚ) • A - (2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 ∧
      A * ((1 / 2 : ℚ) • (A - (5 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ))) = 1 ∧
      ((1 / 2 : ℚ) • (A - (5 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ))) * A = 1) ∧
    ∀ (R : Type*) [CommRing R] (M : Matrix (Fin 2) (Fin 2) R),
      M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, fun R _ M => four_zeros M⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

end Arche.Developments.FourZeros.Claim1
