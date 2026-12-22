import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check05

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℚ
def A : M := !![2,0;0,3]
def B : M := !![6,0;0,1]
def C : M := !![1,5;-1,1]
def D : M := !![3,0;0,3]
def E : M := !![0,6;1,0]
def F : M := !![1/2,0;0,1/3]

-- Matrices in SL₂ are precisely the matrices of determinant one.
def inCoset (X : M) := ∃ Y : M, Y.det = 1 ∧ A * Y = X

theorem certificate :
    A.det = 6 ∧ A * F = 1 ∧ F * A = 1 ∧
    (∀ X, inCoset X ↔ X.det = A.det) ∧
    B.det = 6 ∧ C.det = 6 ∧ D.det = 9 ∧ E.det = -6 ∧ F.det = 1/6 ∧
    inCoset B ∧ inCoset C ∧ ¬ inCoset D ∧ ¬ inCoset E ∧ ¬ inCoset F := by
  have af : A * F = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,F,mul_apply,Fin.sum_univ_two]
  have fa : F * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,F,mul_apply,Fin.sum_univ_two]
  have h (X : M) : inCoset X ↔ X.det = A.det := by
    constructor
    · rintro ⟨Y, hy, rfl⟩
      rw [det_mul, hy, mul_one]
    · intro hx
      exact ⟨F * X, by rw [det_mul, hx, ← det_mul, fa, det_one],
        by rw [← mul_assoc, af, one_mul]⟩
  refine ⟨?_, af, fa, h, ?_⟩
  all_goals simp only [h, A,B,C,D,E,F,det_fin_two_of]; norm_num

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check05
