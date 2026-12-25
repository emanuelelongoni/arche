import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.TwoTables.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.bases.matrix.two-tables`, stated in the opening: the
reflection of the plane in the line through `(0, 0)` and `(1, 2)`.

The plane is `EuclideanSpace ℝ (Fin 2)`, the pairs of real numbers with the usual inner product, and
`!₂[x, y]` is the pair `(x, y)`.
-/

/-- The orthogonal reflection of the plane in the line that is spanned by `(1, 2)`. -/
noncomputable def mirror (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Submodule.span ℝ {(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))}).reflection v

/-- The matrix of the four strange numbers. -/
noncomputable def strange : Matrix (Fin 2) (Fin 2) ℝ := !![-3/5, 4/5; 4/5, 3/5]

/-- The matrix with the columns `u = (1, 2)` and `w = (2, -1)`. -/
def P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -1]

/-- The easy table. -/
def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The mirror in coordinates. -/
theorem mirror_apply (x y : ℝ) :
    mirror !₂[x, y] = !₂[-3/5 * x + 4/5 * y, 4/5 * x + 3/5 * y] := by
  rw [mirror, Submodule.reflection_singleton_apply]
  have h : ‖(!₂[1, 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  ext i
  fin_cases i <;> simp [h, PiLp.inner_apply, Fin.sum_univ_two] <;> ring

/-- The claim `m1`. -/
theorem certificate :
    -- the reflection is linear
    IsLinearMap ℝ mirror ∧
    -- the images of the four vectors
    mirror !₂[1, 0] = !₂[-3/5, 4/5] ∧
    mirror !₂[0, 1] = !₂[4/5, 3/5] ∧
    mirror !₂[1, 2] = !₂[1, 2] ∧
    mirror !₂[2, -1] = -!₂[2, -1] ∧
    -- `P P = 5`, the inverse of `P`, and the way from the easy table to the other one
    P * P = !![5, 0; 0, 5] ∧
    IsUnit P ∧
    P⁻¹ = (1 / 5 : ℝ) • P ∧
    P * D * P⁻¹ = strange ∧
    -- the square of the matrix is the identity
    strange * strange = 1 := by
  have hPP : P * P = !![5, 0; 0, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP : P * ((1 / 5 : ℝ) • P) = 1 := by
    rw [mul_smul_comm, hPP]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinv : P⁻¹ = (1 / 5 : ℝ) • P := Matrix.inv_eq_right_inv hP
  refine ⟨⟨fun v w => map_add _ v w, fun c v => map_smul _ c v⟩, ?_, ?_, ?_, ?_, hPP,
    IsUnit.of_mul_eq_one _ hP, hinv, ?_, ?_⟩
  · rw [mirror_apply]; norm_num
  · rw [mirror_apply]; norm_num
  · rw [mirror_apply]; norm_num
  · rw [mirror_apply]
    ext i
    fin_cases i <;> norm_num
  · rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, D, strange, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [strange, Matrix.mul_apply, Fin.sum_univ_two]

end Arche.Developments.TwoTables.Claim1
