import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoIslands.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.spec.pieces.two-islands`, stated in the problem "Almost a
projection".
-/

open Matrix

/-- The corrected matrix `3T² - 2T³`. -/
def correct {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℝ) : Matrix n n ℝ :=
  3 • T ^ 2 - 2 • T ^ 3

/-- The claim `m4`. -/
theorem certificate :
    (∀ (n : Type*) [Fintype n] [DecidableEq n] (T : Matrix n n ℝ), (T ^ 2 - T) ^ 2 = 0 →
      correct T ^ 2 = correct T ∧ correct T * T = T * correct T ∧
      ∀ v : n → ℝ, T *ᵥ v = v ∨ T *ᵥ v = 0 → correct T *ᵥ v = T *ᵥ v) ∧
    -- the two examples, which satisfy the assumption
    ((!![1, 1; 0, 1] ^ 2 - !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 ∧
      correct !![1, 1; 0, 1] = 1) ∧
    ((!![0, 1; 0, 0] ^ 2 - !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 ∧
      correct !![0, 1; 0, 0] = 0) := by
  refine ⟨fun n _ _ T h => ⟨?_, ?_, fun v hv => ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have key : correct T ^ 2 - correct T = (T ^ 2 - T) ^ 2 * (4 * T ^ 2 - 4 * T - 3) := by
      unfold correct
      noncomm_ring
    rw [h, zero_mul] at key
    exact sub_eq_zero.1 key
  · unfold correct
    noncomm_ring
  · have h2 : T ^ 2 *ᵥ v = T *ᵥ (T *ᵥ v) := by rw [pow_two, mulVec_mulVec]
    have h3 : T ^ 3 *ᵥ v = T *ᵥ (T *ᵥ (T *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, pow_succ, pow_two]
    rw [correct, sub_mulVec, smul_mulVec, smul_mulVec, h2, h3]
    rcases hv with hv | hv
    · rw [hv, hv, hv]
      module
    · simp [hv]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [correct, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

end Arche.Developments.TwoIslands.Claim4
