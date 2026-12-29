import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Rotation

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def A : M := !![0,1;0,0]
def B : M := !![0,0;-1,0]

lemma shear (N : M) (hn : N^2 = 0) (h : ℝ) : exp (h • N) = 1 + h • N := by
  rw [exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn'
    rw [Finset.mem_range,not_lt] at hn'
    rw [smul_pow,pow_eq_zero_of_le hn' hn,smul_zero,smul_zero]

lemma rotate (J : M) (hj : J^2 = -1) (t : ℝ) :
    exp (t • J) = Real.cos t • (1 : M) + Real.sin t • J := by
  have even (n : ℕ) : J ^ (2*n) = (-1:ℝ)^n • (1 : M) := by
    rw [pow_mul,hj,show (-1:M) = (-1:ℝ) • (1:M) by simp,smul_pow,one_pow]
  rw [exp_eq_tsum ℝ]
  refine HasSum.tsum_eq (HasSum.even_add_odd ?_ ?_)
  · convert (Real.hasSum_cos t).smul_const (1:M) using 1
    funext n
    rw [smul_pow,even,smul_smul,smul_smul]
    congr 1
    ring
  · convert (Real.hasSum_sin t).smul_const J using 1
    funext n
    rw [smul_pow,pow_succ J,even,smul_mul_assoc,one_mul,smul_smul,smul_smul]
    congr 1
    ring

theorem certificate (h t : ℝ) :
    A^2 = 0 ∧ B^2 = 0 ∧
    exp (h • A) = 1 + h • A ∧ exp (h • A) = !![1,h;0,1] ∧
    exp (h • B) = 1 + h • B ∧ exp (h • B) = !![1,0;-h,1] ∧
    A*B = !![-1,0;0,0] ∧ B*A = !![0,0;0,-1] ∧
    A*B - B*A = !![-1,0;0,1] ∧
    exp (t • (A+B)) = !![Real.cos t,Real.sin t;-Real.sin t,Real.cos t] := by
  have ha : A^2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hb : B^2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hj : (A+B)^2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A,B,pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  rw [shear A ha,shear B hb,rotate _ hj]
  refine ⟨ha,hb,rfl,?_,rfl,?_,?_,?_,?_,?_⟩
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Rotation
