import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Stretch
open Matrix
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
def A : M := !![0,-3;2,0]
def U : M := !![0,-1;1,0]
def P : M := diagonal ![2,3]

theorem gram : Aᵀ * A = diagonal ![4,9] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, diagonal, Matrix.mul_apply, Fin.sum_univ_two]

theorem unique (V R : M) (orth : Vᵀ * V = 1) (pos : R.PosDef) (fac : A = V * R) :
    R = P ∧ V = U := by
  have symm : Rᵀ = R := by simpa [IsHermitian] using pos.isHermitian
  have sq : R * R = diagonal ![4,9] := by
    rw [← gram, fac, transpose_mul, symm, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, orth, Matrix.one_mul]
  have com : R * diagonal ![4,9] = diagonal ![4,9] * R := by
    rw [← sq, Matrix.mul_assoc]
  have off (i j : Fin 2) (h : i ≠ j) : R i j = 0 := by
    have e := congrArg (fun B : M => B i j) com
    fin_cases i <;> fin_cases j <;> norm_num at h <;> simp at e ⊢ <;> linarith
  have d (i : Fin 2) : R i i = ![2,3] i := by
    have e := congrArg (fun B : M => B i i) sq
    have hp := pos.diag_pos (i := i)
    fin_cases i <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,off 0 1 (by decide),off 1 0 (by decide)] at e hp ⊢ <;>
      nlinarith
  have eq : R = P := by
    ext i j
    by_cases h : i = j
    · subst j; simpa [P] using d i
    · simp [P,off i j h,h]
  refine ⟨eq,?_⟩
  rw [eq] at fac
  ext i j
  have h := congrArg (fun B : M => B i j) fac
  fin_cases i <;> fin_cases j <;> norm_num [A,P,U] at h ⊢ <;> linarith

theorem solution :
    A = U * P ∧ Uᵀ * U = 1 ∧ Pᵀ = P ∧ P.PosDef ∧ P ^ 2 = Aᵀ * A ∧
    P 0 0 = 2 ∧ P 1 1 = 3 ∧
    (∀ x y : ℝ, U *ᵥ ![x,y] = ![-y,x]) ∧
    (∀ V R : M, Vᵀ * V = 1 → R.PosDef → A = V * R → R = P ∧ V = U) := by
  refine ⟨?_,?_,?_,?_,?_,by simp [P],by simp [P],?_,unique⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,U,P]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.mul_apply,Fin.sum_univ_two]
  · simp [P]
  · apply PosDef.diagonal; intro i; fin_cases i <;> norm_num
  · rw [sq,gram]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,diagonal,Matrix.mul_apply,Fin.sum_univ_two]
  · intro x y
    ext i
    fin_cases i <;> simp [U,mulVec,dotProduct,Fin.sum_univ_two]

end
end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Stretch
