import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.Determinant
open Matrix

theorem change {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (D E P : Matrix ι ι K) (h : E = Pᵀ * D * P) :
    E.det = P.det ^ 2 * D.det := by
  rw [h, det_mul, det_mul, det_transpose, mul_right_comm, pow_two]

end Arche.Lessons.Astra.ClaimsDevLinFormsDiagonalTableOfSquares1.Determinant
