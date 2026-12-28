import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Birds
noncomputable section
open Matrix Polynomial
def A : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,2;1,0,0;0,1,1]
def v : Fin 3 → ℤ := ![1,0,0]
def rows : Fin 7 → Fin 3 → ℤ :=
  ![![1,0,0],![0,1,0],![1,0,1],![2,1,1],![3,2,2],![6,3,4],![11,6,7]]

lemma cube : A^3 = A^2 + A + 1 := by decide

theorem birds :
    A.charpoly = X^3-X^2-X-1 ∧ A^3 = A^2+A+1 ∧
    (∀ m : Fin 7, (A^m.val) *ᵥ v = rows m) ∧
    (∀ {M : Type*} [AddCommGroup M] [Module ℤ M] (u : (Fin 3 → ℤ) →ₗ[ℤ] M)
      (w : Fin 3 → ℤ) (m : ℕ), u ((A^(m+3)) *ᵥ w) =
        u ((A^(m+2)) *ᵥ w) + u ((A^(m+1)) *ᵥ w) + u ((A^m) *ᵥ w)) := by
  refine ⟨?_,cube,?_,?_⟩
  · simp [charpoly,det_fin_three,charmatrix,A]
    ring
  · intro m
    fin_cases m <;> decide
  intro M inst mod u w m
  rw [pow_add,cube,mul_add,mul_add,mul_one,← pow_add,← pow_succ,add_mulVec,add_mulVec,
    map_add,map_add]

theorem backwards : A*(A^2-A-1) = 1 ∧ (A^2-A-1) *ᵥ v = ![0,-1,1] := by decide

theorem newborn :
    let T : Matrix (Fin 3) (Fin 3) ℚ := !![0,1,2;1,0,0;0,1,1]
    let w : Fin 3 → ℚ := ![1,0,0]
    LinearIndependent ℚ ![w,T *ᵥ w,(T^2) *ᵥ w] := by
  intro T w
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have eq (j : Fin 3) := congrFun h j
  have e := eq 0
  have f := eq 1
  have k := eq 2
  norm_num [Fin.sum_univ_succ, T,w,mulVec,dotProduct,pow_two,Matrix.mul_apply] at e f k
  fin_cases i <;> simp <;> linarith
end
end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Birds
