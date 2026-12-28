import Arche.Lessons.Next.C4Numeric.SmallPivot

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Condition

open Matrix Arche.Lessons.Next.C4Numeric.SmallPivot
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def κ (A : Matrix n n ℝ) : ℝ := ‖A‖ * ‖A⁻¹‖

private lemma gram (A : Matrix n n ℝ) : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self]

private lemma square (A : Matrix n n ℝ) : κ (Aᵀ * A) = κ A ^ 2 := by
  have tr : ‖A⁻¹ᵀ‖ = ‖A⁻¹‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  unfold κ
  rw [gram, Matrix.mul_inv_rev, ← transpose_nonsing_inv,
    show ‖A⁻¹ * A⁻¹ᵀ‖ = ‖A⁻¹ᵀ‖ * ‖A⁻¹ᵀ‖ by simpa only [transpose_transpose] using gram A⁻¹ᵀ, tr]
  ring

noncomputable def opening : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0.99; 0.99, 1]

theorem condition :
    (∀ A : Matrix n n ℝ, IsUnit A → κ (Aᵀ * A) = κ A ^ 2) ∧
    IsUnit opening ∧ κ opening = 199 ∧ κ (openingᵀ * opening) = 39601 := by
  have ha : IsUnit opening := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [opening, det_fin_two]
  have hi : opening⁻¹ = !![10000/199, -9900/199; -9900/199, 10000/199] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [opening, Matrix.mul_apply, Fin.sum_univ_two]
  have h : ‖opening‖ = 1.99 := by
    unfold opening
    refine le_antisymm (norm_le_of (by norm_num) fun x y => ?_)
      (le_norm_of 1 1 (by norm_num) (by norm_num))
    nlinarith [sq_nonneg (x-y)]
  have g : ‖opening⁻¹‖ = 100 := by
    rw [hi]
    refine le_antisymm (norm_le_of (by norm_num) fun x y => ?_)
      (le_norm_of 1 (-1) (by norm_num) (by norm_num))
    nlinarith [sq_nonneg (x+y)]
  have z : κ opening = 199 := by norm_num [κ, h, g]
  refine ⟨fun A _ => square A, ha, z, ?_⟩
  rw [square, z]
  norm_num

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Condition
