import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Inverse
open Matrix

def A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0.99;0.99,1]
noncomputable def v (k : ℕ) := (A⁻¹ ^ k) *ᵥ ![1,0]
def close (k : ℕ) (r : ℝ) := v k 0 ≠ 0 ∧ |v k 1 / v k 0 - r| < 1 / 10^8

theorem opening :
    (∀ x, A *ᵥ x = ![1,0] ↔ x = ![100/1.99, -99/1.99]) ∧
    close 1 (-0.99) ∧ close 2 (-0.99994950) ∧ close 3 (-0.99999975) := by
  have hi : A⁻¹ = !![100/1.99,-99/1.99;-99/1.99,100/1.99] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, mul_apply, Fin.sum_univ_two, one_apply]
  constructor
  · intro x
    simp [A, funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_two]
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
  · norm_num [close, v, hi, pow_succ, mulVec, dotProduct, mul_apply, Fin.sum_univ_two, abs_lt]
end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Inverse
