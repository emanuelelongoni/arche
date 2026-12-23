import Mathlib
namespace Arche.Lessons.LinearOde.FalseSum
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def A : M := !![0,1;0,0]
def B : M := !![0,0;1,0]

private lemma truncate (T : M) (h : T^2 = 0) : exp T = 1 + T := by
  rw [exp_eq_tsum ℂ]
  change (∑' k : ℕ, (k.factorial : ℂ)⁻¹ • T ^ k) = _
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    rw [pow_eq_zero_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)) h, smul_zero]

/-- ana.ode.false-sum.witness. Two square-zero matrix units. -/
theorem counterexample :
    A^2 = 0 ∧ B^2 = 0 ∧ exp A * exp B = !![2,1;1,1] ∧
    (A+B)ᵀ = A+B ∧ (A+B)^2 = 1 ∧
    exp (A+B) 0 0 = exp (A+B) 1 1 ∧ exp (A+B) ≠ exp A * exp B := by
  have ha : A^2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : B^2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have prod : exp A * exp B = !![2,1;1,1] := by
    rw [truncate A ha, truncate B hb]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have sym : (A+B)ᵀ = A+B := by ext i j; fin_cases i <;> fin_cases j <;> simp [A,B]
  have inv : (A+B)^2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B,sq,Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  -- The swap commutes with every power, hence with the exponential.
  have diag : exp (A+B) 0 0 = exp (A+B) 1 1 := by
    have e := congrArg (fun T : M => T 0 1) (Commute.refl (A+B)).exp_right.eq
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply] at e
    simpa [A,B] using e.symm
  refine ⟨ha,hb,prod,sym,inv,diag,fun eq => ?_⟩
  rw [eq,prod] at diag
  norm_num at diag
end
end Arche.Lessons.LinearOde.FalseSum
