import Mathlib.Analysis.Matrix.Order

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Order
open Matrix
open scoped MatrixOrder ComplexOrder

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Turning first conjugates the positive factor. Invertibility of A is unnecessary
once the unitary factor is given. -/
theorem m3 (A U P : Matrix n n 𝕜) (hA : A = U * P) (hP : P.PosSemidef)
    (hU : Uᴴ * U = 1) :
    let Q := U * P * Uᴴ
    A = Q * U ∧ Q.PosSemidef ∧ Q ^ 2 = A * Aᴴ ∧ Q = CFC.sqrt (A * Aᴴ) ∧
      (U * P = P * U ↔ A * Aᴴ = Aᴴ * A) := by
  intro Q
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hQ : Q.PosSemidef := hP.mul_mul_conjTranspose_same U
  have factor : A = Q * U := by
    rw [hA, show Q = U * P * Uᴴ from rfl, Matrix.mul_assoc, hU, Matrix.mul_one]
  have left : Q * Q = A * Aᴴ := by
    symm
    rw [factor, conjTranspose_mul, hQ.isHermitian.eq, ← Matrix.mul_assoc (Q * U) Uᴴ Q,
      Matrix.mul_assoc Q U Uᴴ, hU', Matrix.mul_one]
  have right : P * P = Aᴴ * A := by
    rw [hA, conjTranspose_mul, hP.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  have root : Q = CFC.sqrt (A * Aᴴ) := (CFC.sqrt_unique left hQ.nonneg).symm
  refine ⟨factor, hQ, by rw [sq, left], root, ?_⟩
  constructor
  · intro comm
    have eq : Q = P := by
      rw [show Q = U * P * Uᴴ from rfl, comm, Matrix.mul_assoc, hU', Matrix.mul_one]
    rw [← left, ← right, eq]
  · intro normal
    have eq : Q = P := by
      rw [root, normal, CFC.sqrt_unique right hP.nonneg]
    exact hA.symm.trans (factor.trans (congrArg (· * U) eq))

end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Order
