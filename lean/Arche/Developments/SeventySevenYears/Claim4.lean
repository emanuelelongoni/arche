import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SeventySevenYears.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.det.clever.seventy-seven-years`, stated in the section
"A way through a larger space".

Real space is `EuclideanSpace ℝ (Fin 3)`, with the usual length, inner product and angle.
-/

open Matrix InnerProductGeometry

/-- The matrix with the rows `v` and `w`. -/
def rows (v w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![fun j => v j, fun j => w j]

/-- The determinant of the columns `j` and `k` of a matrix with two rows. -/
def minor (A : Matrix (Fin 2) (Fin 3) ℝ) (j k : Fin 3) : ℝ := (A.submatrix id ![j, k]).det

/-- The determinant of `A Aᵀ` from lengths and the inner product. -/
theorem det_gram (v w : EuclideanSpace ℝ (Fin 3)) :
    (rows v w * (rows v w)ᵀ).det = ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  simp only [rows, det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, of_apply,
    cons_val_zero, cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

/-- The determinant of `A Aᵀ` is the sum of the squares of the three small determinants. -/
theorem det_gram_eq_sum (A : Matrix (Fin 2) (Fin 3) ℝ) :
    (A * Aᵀ).det = minor A 0 1 ^ 2 + minor A 0 2 ^ 2 + minor A 1 2 ^ 2 := by
  simp [minor, det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- The claim `m4`. -/
theorem certificate :
    (∀ v w : EuclideanSpace ℝ (Fin 3),
      (rows v w * (rows v w)ᵀ).det = ‖v‖ ^ 2 * ‖w‖ ^ 2 - inner ℝ v w ^ 2 ∧
      (rows v w * (rows v w)ᵀ).det =
        minor (rows v w) 0 1 ^ 2 + minor (rows v w) 0 2 ^ 2 + minor (rows v w) 1 2 ^ 2 ∧
      (v ≠ 0 → w ≠ 0 →
        (rows v w * (rows v w)ᵀ).det = ‖v‖ ^ 2 * ‖w‖ ^ 2 * Real.sin (angle v w) ^ 2)) ∧
    -- the example `v = (1, 2, 2)`, `w = (2, 0, 1)`
    (∀ v w : EuclideanSpace ℝ (Fin 3), v = !₂[1, 2, 2] → w = !₂[2, 0, 1] →
      |minor (rows v w) 0 1| = 4 ∧ |minor (rows v w) 0 2| = 3 ∧ |minor (rows v w) 1 2| = 2 ∧
      ‖v‖ ^ 2 = 9 ∧ ‖w‖ ^ 2 = 5 ∧ inner ℝ v w = 4 ∧
      (rows v w * (rows v w)ᵀ).det = 29) ∧
    ((4 : ℝ) ^ 2 + 3 ^ 2 + 2 ^ 2 = 29 ∧ (29 : ℝ) = 9 * 5 - 4 ^ 2) := by
  refine ⟨fun v w => ⟨det_gram v w, det_gram_eq_sum _, fun _ _ => ?_⟩, ?_, by norm_num⟩
  · rw [det_gram, Real.sin_sq, ← cos_angle_mul_norm_mul_norm]
    ring
  · rintro v w rfl rfl
    have h1 : ‖(!₂[1, 2, 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 9 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three]
      norm_num
    have h2 : ‖(!₂[2, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 5 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three]
      norm_num
    have h3 : inner ℝ (!₂[1, 2, 2] : EuclideanSpace ℝ (Fin 3)) !₂[2, 0, 1] = 4 := by
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_three]
      norm_num
    refine ⟨?_, ?_, ?_, h1, h2, h3, ?_⟩
    · simp [minor, rows, det_fin_two]
      norm_num
    · simp [minor, rows, det_fin_two]
      norm_num
    · simp [minor, rows, det_fin_two]
    · rw [det_gram, h1, h2, h3]
      norm_num

end Arche.Developments.SeventySevenYears.Claim4
