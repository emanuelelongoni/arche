import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TestsForAnEquation.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.spectral.adjoint.tests-for-an-equation`, stated in the
opening and in the section "The tests".
-/

open Matrix

/-- The matrix of the three equations, read as an operator that does not use the third number. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; 0, 2, 0; 1, 1, 0]

/-- The claim `m1`. -/
theorem certificate :
    -- the three equations have a solution if and only if `b₁ + b₂ = b₃`
    (∀ b₁ b₂ b₃ : ℝ, (∃ x y : ℝ, x - y = b₁ ∧ 2 * y = b₂ ∧ x + y = b₃) ↔ b₁ + b₂ = b₃) ∧
    -- the transposed matrix sends exactly the multiples of `(1, 1, -1)` to `0`
    (∀ w : Fin 3 → ℝ, Aᵀ *ᵥ w = 0 ↔ ∃ c : ℝ, w = c • ![1, 1, -1]) := by
  refine ⟨fun b₁ b₂ b₃ => ⟨?_, fun h => ?_⟩, fun w => ⟨fun h => ?_, ?_⟩⟩
  · rintro ⟨x, y, h1, h2, h3⟩
    linear_combination h3 - h1 - h2
  · exact ⟨b₁ + b₂ / 2, b₂ / 2, by ring, by ring, by linear_combination h⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [A, mulVec, dotProduct, Fin.sum_univ_three, transpose_apply, of_apply, cons_val,
      Pi.zero_apply] at h0 h1
    refine ⟨w 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp
      linear_combination (h1 - h0) / 2
    · simp
      linear_combination h0
  · rintro ⟨c, rfl⟩
    funext i
    fin_cases i
    · simp [A, mulVec, dotProduct, Fin.sum_univ_three]
    · simp [A, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [A, mulVec, dotProduct, Fin.sum_univ_three]

end Arche.Developments.TestsForAnEquation.Claim1
