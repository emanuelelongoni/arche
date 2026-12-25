import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Basis

set_option autoImplicit false

namespace Arche.Developments.InAndOut.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.tensors.maps.in-and-out`, stated in the problem
"Is there another trace?".
-/

variable {K : Type*} [Field K] {n : ℕ}

/-- Only the matrix 0 has `tr(AT) = 0` for all `T`. -/
theorem eq_zero_of_trace (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ T : Matrix (Fin n) (Fin n) K, (A * T).trace = 0) : A = 0 := by
  ext i j
  simpa [Matrix.trace_mul_single] using h (Matrix.single j i 1)

/-- Every linear function of a matrix is `T ↦ tr(AT)` for some `A`. -/
theorem exists_matrix (φ : Matrix (Fin n) (Fin n) K →ₗ[K] K) :
    ∃ A : Matrix (Fin n) (Fin n) K, ∀ T, φ T = (A * T).trace := by
  refine ⟨fun i j => φ (Matrix.single j i 1), fun T => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single T]
  simp only [map_sum, Matrix.trace, Matrix.diag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- The claim `m5`. (Nothing changes for `n = 0`, so `n ≥ 1` is not needed.) -/
theorem certificate (K : Type*) [Field K] (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) K,
      (∀ T : Matrix (Fin n) (Fin n) K, (A * T).trace = 0) → A = 0) ∧
    (∀ φ : Matrix (Fin n) (Fin n) K →ₗ[K] K,
      ∃! A : Matrix (Fin n) (Fin n) K, ∀ T, φ T = (A * T).trace) ∧
    (∀ φ : Matrix (Fin n) (Fin n) K →ₗ[K] K, (∀ S T, φ (S * T) = φ (T * S)) →
      ∃ c : K, ∀ T, φ T = c * T.trace) := by
  refine ⟨eq_zero_of_trace, fun φ => ?_, fun φ h => ?_⟩
  · obtain ⟨A, hA⟩ := exists_matrix φ
    refine ⟨A, hA, fun B hB => sub_eq_zero.1 (eq_zero_of_trace _ fun T => ?_)⟩
    rw [Matrix.sub_mul, Matrix.trace_sub, ← hA, ← hB, sub_self]
  · obtain ⟨A, hA⟩ := exists_matrix φ
    have hc : ∀ S, A * S = S * A := fun S => sub_eq_zero.1 (eq_zero_of_trace _ fun T => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, ← hA, h, hA, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (A * T) S, ← Matrix.mul_assoc, sub_self])
    obtain ⟨c, rfl⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := A) fun i j _ => (hc (Matrix.single i j 1)).symm
    refine ⟨c, fun T => ?_⟩
    rw [hA, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul]

end Arche.Developments.InAndOut.Claim5
