import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Squares
open Matrix Polynomial
noncomputable section

def A : Matrix (Fin 2) (Fin 2) ℝ := !![4,0;3,5]

lemma gram : Aᵀ * A = !![25,15;15,25] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_two]

theorem check :
    (Aᵀ * A) *ᵥ ![1,1] = (40 : ℝ) • ![1,1] ∧
    (Aᵀ * A) *ᵥ ![1,-1] = (10 : ℝ) • ![1,-1] ∧
    A.det = 20 ∧ A.det^2 = 40*10 := by
  rw [gram]
  refine ⟨?_,?_,by norm_num [A,det_fin_two],by norm_num [A,det_fin_two]⟩ <;>
    ext i <;> fin_cases i <;> norm_num [mulVec,dotProduct,Fin.sum_univ_two]

theorem ordered :
    A.toEuclideanLin.singularValues 0 ^ 2 = 40 ∧
    A.toEuclideanLin.singularValues 1 ^ 2 = 10 := by
  let T := A.toEuclideanLin
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h := T.isSymmetric_adjoint_comp_self.charpoly_eq hd
  rw [Fin.prod_univ_two,← T.sq_singularValues_fin hd,← T.sq_singularValues_fin hd] at h
  have eq : (T.adjoint ∘ₗ T).charpoly = (Aᵀ * A).charpoly := by
    unfold T
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_eq_toLin_orthonormal,
      ← Matrix.toLin_mul,Matrix.charpoly_toLin]
    simp
  rw [eq,gram,charpoly_fin_two] at h
  have hx := congrArg (Polynomial.eval (40:ℝ)) h
  have hy := congrArg (Polynomial.eval (10:ℝ)) h
  norm_num [trace_fin_two,det_fin_two,mul_eq_zero,sub_eq_zero] at hx hy
  have le := T.singularValues_antitone (show (0:ℕ) ≤ 1 by decide)
  have bound := pow_le_pow_left₀ (T.singularValues_nonneg 1) le 2
  change T.singularValues 0 ^ 2 = 40 ∧ T.singularValues 1 ^ 2 = 10
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> constructor <;> nlinarith

end
end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Squares
