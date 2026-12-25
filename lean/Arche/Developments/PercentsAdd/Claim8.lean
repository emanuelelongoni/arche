import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.linearise.determinant.percents-add`, stated in the margin
note "drop".
-/

open Matrix

/-- The velocity of the stream in the figure. -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0.8; 0, -1]

/-- The claim `m8`, for every real `t`. -/
theorem certificate (t : ℝ) :
    NormedSpace.exp (t • A) =
      !![Real.exp t, 0.8 * (Real.exp t - Real.exp (-t)) / 2; 0, Real.exp (-t)] ∧
    (NormedSpace.exp (t • A)).det = 1 := by
  -- the columns of `U` are the directions that `A` only stretches, by `1` and by `-1`
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, -0.4; 0, 1]
  have inv : U⁻¹ = !![1, 0.4; 0, 1] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, mul_apply, Fin.sum_univ_two]
  have unit : IsUnit U := by
    rw [isUnit_iff_isUnit_det]
    simp [U, det_fin_two]
  have split : t • A = U * diagonal ![t, -t] * U⁻¹ := by
    rw [inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, U, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, diagonal_apply]
    ring
  have value : NormedSpace.exp (t • A) =
      !![Real.exp t, 0.8 * (Real.exp t - Real.exp (-t)) / 2; 0, Real.exp (-t)] := by
    rw [split, exp_conj _ _ unit, exp_diagonal, inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, diagonal_apply, Pi.coe_exp,
        ← Real.exp_eq_exp_ℝ]
    ring
  refine ⟨value, ?_⟩
  rw [value, det_fin_two]
  simp [← Real.exp_add]

end Arche.Developments.PercentsAdd.Claim8
