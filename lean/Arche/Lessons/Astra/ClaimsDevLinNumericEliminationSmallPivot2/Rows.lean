import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Rows

noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Subtract the pivot row times the entry ratio from each row below it. -/
def eliminate {n : ℕ} (k : Fin n) (A : Mat n) : Mat n :=
  Matrix.of fun i j => if k < i then A i j - (A i k / A k k) * A k j else A i j

def largest (A : Mat 2) :=
  max (max |A 0 0| |A 0 1|) (max |A 1 0| |A 1 1|)

def result (A : Mat 2) (mult last size : ℝ) (grows : Prop) : Prop :=
  A 1 0 / A 0 0 = mult ∧ (eliminate 0 A) 1 0 = 0 ∧ (eliminate 0 A) 1 1 = last ∧
  largest A = size ∧ (100 * largest A < largest (eliminate 0 A) ↔ grows) ∧
  (100 * largest A < |mult| ↔ grows)

theorem large_multipliers :
    result !![0.001,1;1,1] 1000 (-999) 1 True ∧
    result !![1,1;0.001,1] (1/1000) 0.999 1 False ∧
    result !![0.002,1;0.001,1] (1/2) (1/2) 1 False ∧
    result !![0.002,-1;1,3] 500 503 3 True := by
  norm_num [result,largest,eliminate,max_def]

theorem grow_by_half :
    let A : Mat 4 := !![1,0,0,8; -1/2,1,0,8; -1/2,-1/2,1,8; -1/2,-1/2,-1/2,8]
    let B := eliminate 0 A
    let C := eliminate 1 B
    let D := eliminate 2 C
    B = !![1,0,0,8; 0,1,0,12; 0,-1/2,1,12; 0,-1/2,-1/2,12] ∧
    C = !![1,0,0,8; 0,1,0,12; 0,0,1,18; 0,0,-1/2,18] ∧
    D = !![1,0,0,8; 0,1,0,12; 0,0,1,18; 0,0,0,27] ∧
    D.col 3 = ![8,12,18,27] ∧
    (∀ i : Fin 3, D i.succ 3 = (3/2) * D i.castSucc 3) := by
  intro A B C D
  have hb : B = !![1,0,0,8; 0,1,0,12; 0,-1/2,1,12; 0,-1/2,-1/2,12] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B,A,eliminate]
  have hc : C = !![1,0,0,8; 0,1,0,12; 0,0,1,18; 0,0,-1/2,18] := by
    unfold C
    rw [hb]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [eliminate]
  have hd : D = !![1,0,0,8; 0,1,0,12; 0,0,1,18; 0,0,0,27] := by
    unfold D
    rw [hc]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [eliminate]
  refine ⟨hb,hc,hd,?_,?_⟩
  · rw [hd]
    ext i
    fin_cases i <;> rfl
  · rw [hd]
    intro i
    fin_cases i <;> norm_num

end
end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot2.Rows
