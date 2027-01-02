import Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Nearest

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn3.Diagonal

open Matrix Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Nearest

/-- Among orthogonal matrices of determinant t, diag(1,t) minimizes
the squared distance to diag(a,b) when a ≥ b ≥ 0. -/
theorem bound (a b t : ℝ) (h : b ≤ a) (hb : 0 ≤ b) (ht : t = 1 ∨ t = -1)
    (X : Mat (Fin 2)) (hx : Xᵀ * X = 1) (hd : X.det = t) :
    (a - 1)^2 + (b - t)^2 ≤ cost ((!![a, 0; 0, b] : Mat (Fin 2)) - X) := by
  have first := unitcol X hx 0
  have second := unitcol X hx 1
  simp only [Fin.sum_univ_two] at first second
  have orth : X 0 0 * X 0 1 + X 1 0 * X 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Mat (Fin 2) => M 0 1) hx
  rw [Matrix.det_fin_two] at hd
  have diag : X 1 1 = t * X 0 0 := by
    linear_combination X 0 0 * hd - X 1 1 * first + X 1 0 * orth
  have le : X 0 0 ≤ 1 := by nlinarith [sq_nonneg (X 1 0)]
  have nonneg : 0 ≤ a + b * t := by rcases ht with rfl | rfl <;> linarith
  have sq : t^2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  simp [cost, Fin.sum_univ_two]
  nlinarith only [first, second, sq, congrArg (fun z => b * z) diag,
    mul_nonneg nonneg (sub_nonneg.mpr le)]

end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn3.Diagonal
