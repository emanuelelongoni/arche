import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.SixteenMatrices.Claim4

open Matrix

/-!
Certificate for the claim `m4` of `dev.lin.rank.normal.sixteen-matrices`: the section "When source
and target are the same".
-/

/-- The matrix `A` of the page. -/
def A (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]

/-- The matrix `B` of the page. -/
def B (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

/-- Only the zero matrix has rank 0. -/
theorem eq_zero_of_rank {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (h : M.rank = 0) :
    M = 0 := by
  have h' : LinearMap.range M.mulVecLin = ⊥ := by
    rw [← finrank_range_mulVecLin] at h
    exact Submodule.finrank_eq_zero.1 h
  rw [LinearMap.range_eq_bot] at h'
  ext i j
  simpa using congrFun (LinearMap.congr_fun h' (Pi.single j 1)) i

/-- A column times a row has rank 1 if it is not the zero matrix. -/
theorem rank_eq_one {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (u w : Fin 2 → K)
    (h : M = vecMulVec u w) (h0 : M ≠ 0) : M.rank = 1 := by
  have hle : M.rank ≤ 1 := by rw [h]; exact rank_vecMulVec_le u w
  have hne : M.rank ≠ 0 := fun h => h0 (eq_zero_of_rank M h)
  omega

/-- The matrix that exchanges the two coordinates is invertible. -/
theorem isUnit_swap (K : Type*) [Field K] : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) := by
  rw [isUnit_iff_isUnit_det, det_fin_two_of]
  simp

theorem A_sq (K : Type*) [Field K] : A K ^ 2 = A K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, pow_two]

theorem B_sq (K : Type*) [Field K] : B K ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, pow_two]

theorem A_ne_zero (K : Type*) [Field K] : A K ≠ 0 := fun h => by
  simpa [A] using congrFun (congrFun h 0) 0

theorem B_ne_zero (K : Type*) [Field K] : B K ≠ 0 := fun h => by
  simpa [B] using congrFun (congrFun h 0) 1

/-- The claim `m4`, over every field. -/
theorem certificate (K : Type*) [Field K] :
    (A K).rank = 1 ∧ (B K).rank = 1 ∧ A K ^ 2 = A K ∧ B K ^ 2 = 0 ∧
    -- with two free matrices one leads to the other
    (∃ P Q : Matrix (Fin 2) (Fin 2) K, IsUnit P ∧ IsUnit Q ∧ B K = P * A K * Q) ∧
    -- with one matrix it does not
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) K, IsUnit P ∧ B K = P⁻¹ * A K * P := by
  refine ⟨rank_eq_one _ ![1, 0] ![1, 0] ?_ (A_ne_zero K),
    rank_eq_one _ ![1, 0] ![0, 1] ?_ (B_ne_zero K), A_sq K, B_sq K,
    ⟨1, !![0, 1; 1, 0], isUnit_one, isUnit_swap K, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, vecMulVec_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, vecMulVec_apply]
  · simp [A, B]
  · rintro ⟨P, hP, h⟩
    have hd : IsUnit P.det := (isUnit_iff_isUnit_det P).1 hP
    -- then `A = P B P⁻¹`, so `A = A² = P B² P⁻¹ = 0`
    have hA : A K = P * B K * P⁻¹ := by
      rw [h, mul_assoc, mul_assoc, mul_assoc, mul_nonsing_inv _ hd, mul_one,
        mul_nonsing_inv_cancel_left _ _ hd]
    refine A_ne_zero K ?_
    calc A K = A K ^ 2 := (A_sq K).symm
      _ = P * (B K * (P⁻¹ * P) * B K) * P⁻¹ := by rw [hA]; simp only [pow_two, mul_assoc]
      _ = 0 := by rw [nonsing_inv_mul _ hd, mul_one, ← pow_two, B_sq, mul_zero, zero_mul]

end Arche.Developments.SixteenMatrices.Claim4
