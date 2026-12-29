import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.MatrixSize

open Matrix WithLp

open scoped Matrix.Norms.Frobenius in
private lemma columns {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j, ‖toLp 2 (fun i => A i j)‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_comm]
  simp [EuclideanSpace.norm_sq_eq]

theorem matrix_size {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    (A : Matrix m n ℝ) (G : Matrix k m ℝ)
    (hG : ∀ x : m → ℝ, ‖toLp 2 (G *ᵥ x)‖ = ‖toLp 2 x‖) :
    (open scoped Matrix.Norms.L2Operator in ‖A‖) ≤ (open scoped Matrix.Norms.Frobenius in ‖A‖) ∧
    (open scoped Matrix.Norms.Frobenius in ‖G * A‖ = ‖A‖) := by
  refine ⟨l2_opNorm_le_frobenius_norm A, ?_⟩
  open scoped Matrix.Norms.Frobenius in
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [columns, columns]
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hG (fun i => A i j))

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.MatrixSize
