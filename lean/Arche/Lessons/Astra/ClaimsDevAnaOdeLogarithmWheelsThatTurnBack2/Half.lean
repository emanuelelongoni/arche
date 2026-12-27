import Mathlib

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.Half

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def J (x y : ℝ) : M := !![x,y;0,x]

private lemma square (y : ℝ) : J 0 y ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma formula (x y : ℝ) : exp (J x y) = J (Real.exp x) (Real.exp x * y) := by
  have nil : exp (J 0 y) = 1 + J 0 y := by
    rw [← (exp_series_hasSum_exp' (𝕂 := ℝ) (J 0 y)).tsum_eq,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [pow_eq_zero_of_le hk (square y), smul_zero]
  have decomp : J x y = algebraMap ℝ M x + J 0 y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Algebra.algebraMap_eq_smul_one]
  rw [decomp, NormedSpace.exp_add_of_commute (Algebra.commutes _ _), nil,
    ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

private lemma unique (B : M) (h : exp B = J 4 8) : B = J (Real.log 4) 2 := by
  have c : B * J 4 8 = J 4 8 * B := by
    rw [← h]
    exact (Commute.refl B).exp_right.eq
  have a := congrArg (fun X : M => X 0 0) c
  have b := congrArg (fun X : M => X 0 1) c
  simp [J, Matrix.mul_apply, Fin.sum_univ_two] at a b
  have e : B = J (B 0 0) (B 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J] <;> linarith
  have eq := (congrArg exp e).symm.trans h
  rw [formula] at eq
  have p : Real.exp (B 0 0) = 4 := congrArg (fun X : M => X 0 0) eq
  have q : Real.exp (B 0 0) * B 0 1 = 8 := congrArg (fun X : M => X 0 1) eq
  rw [p] at q
  exact e.trans (congrArg₂ J (by rw [← p, Real.log_exp]) (by linarith))

theorem certificate :
    (J 0 2)^2 = 0 ∧ J 4 8 = (4 : ℝ) • (1 + J 0 2) ∧
    (∀ B : M, exp B = J 4 8 ↔ B = J (Real.log 4) 2) ∧
    ∀ B : M, exp B = J 4 8 → exp ((1/2 : ℝ) • B) = J 2 2 := by
  refine ⟨square _, ?_, fun B => ⟨unique B, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.one_apply]
  · rintro rfl
    rw [formula, Real.exp_log (by norm_num)]
    norm_num
  · intro B h
    have half : (1/2 : ℝ) • J (Real.log 4) 2 = J (Real.log 2) 1 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [J] <;> ring
    rw [unique B h, half, formula, Real.exp_log (by norm_num), mul_one]

end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.Half
