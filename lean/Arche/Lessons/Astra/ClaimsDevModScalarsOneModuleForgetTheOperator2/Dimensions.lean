import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Dimensions
open Matrix Module
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

def twice (T : Mat) : Submodule ℚ Mat where
  carrier := {A | ∀ B : Mat, B * T = T * B → A * B = B * A}
  zero_mem' := fun B _ => by simp
  add_mem' := fun {A C} ha hc B h => by rw [add_mul,mul_add,ha B h,hc B h]
  smul_mem' := fun r A ha B h => by rw [smul_mul_assoc,mul_smul_comm,ha B h]

def scalarT : Mat := !![5,0,0; 0,5,0; 0,0,5]
def diagonalT : Mat := !![1,0,0; 0,2,0; 0,0,2]
def shift : Mat := !![0,1,0; 0,0,1; 0,0,0]
def short : Mat := !![0,1,0; 0,0,0; 0,0,0]

private def proj (T : Mat) {n : ℕ} (entries : Fin n → Fin 3 × Fin 3) :
    twice T →ₗ[ℚ] Fin n → ℚ where
  toFun A i := A.val (entries i).1 (entries i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dim (T : Mat) {n : ℕ} (entries : Fin n → Fin 3 × Fin 3)
    (inj : ∀ A : Mat, A ∈ twice T → (∀ i, A (entries i).1 (entries i).2 = 0) → A = 0)
    (sur : ∀ x : Fin n → ℚ, ∃ A : Mat, A ∈ twice T ∧ ∀ i, A (entries i).1 (entries i).2 = x i) :
    finrank ℚ (twice T) = n := by
  have b : Function.Bijective (proj T entries) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      exact fun A h => Subtype.ext (inj A.val A.property (fun i => congrFun h i))
    · intro x
      obtain ⟨A,hA,e⟩ := sur x
      exact ⟨⟨A,hA⟩,funext e⟩
  simpa using (LinearEquiv.ofBijective _ b).finrank_eq

private lemma poly (T : Mat) (a b c : ℚ) :
    a • (1:Mat) + b • T + c • (T*T) ∈ twice T := by
  intro B h
  have h2 : T*T*B = B*(T*T) := by rw [mul_assoc,← h,← mul_assoc,← h,mul_assoc]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h2,h]

private lemma entries {A B : Mat} (h : A * B = B * A) :
    ∀ i j, (∑ k, A i k * B k j) = ∑ k, B i k * A k j := by
  intro i j
  rw [← Matrix.mul_apply,← Matrix.mul_apply,h]

private lemma one : finrank ℚ (twice scalarT) = 1 := by
  apply dim scalarT ![(0,0)]
  · intro A h e
    have H := entries (h shift (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [shift,scalarT,mul_apply,Fin.sum_univ_succ]))
    have K := entries (h (!![0,0,0; 0,0,0; 1,0,0]) (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [scalarT,mul_apply,Fin.sum_univ_succ]))
    norm_num [Fin.forall_fin_succ,shift,Fin.sum_univ_succ] at H K e
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num <;> grind
  · intro x
    refine ⟨_,poly scalarT (x 0) 0 0,?_⟩
    intro i
    fin_cases i
    simp

private lemma two : finrank ℚ (twice diagonalT) = 2 := by
  apply dim diagonalT ![(0,0),(1,1)]
  · intro A h e
    have H := entries (h (!![0,0,0; 0,0,1; 0,0,0]) (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonalT,mul_apply,Fin.sum_univ_succ]))
    have K := entries (h (!![0,0,0; 0,0,0; 0,1,0]) (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonalT,mul_apply,Fin.sum_univ_succ]))
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ] at H K e
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num <;> grind
  · intro x
    refine ⟨_,poly diagonalT (2*x 0-x 1) (x 1-x 0) 0,?_⟩
    intro i
    fin_cases i <;> norm_num [diagonalT] <;> ring

private lemma three : finrank ℚ (twice shift) = 3 := by
  apply dim shift ![(0,0),(0,1),(0,2)]
  · intro A h e
    have H := entries (h shift rfl)
    norm_num [Fin.forall_fin_succ,shift,Fin.sum_univ_succ] at H e
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num <;> grind
  · intro x
    refine ⟨_,poly shift (x 0) (x 1) (x 2),?_⟩
    intro i
    fin_cases i <;> norm_num [shift,mul_apply,Fin.sum_univ_succ]

private lemma four : finrank ℚ (twice short) = 2 := by
  apply dim short ![(0,0),(0,1)]
  · intro A h e
    have H := entries (h (!![0,0,1; 0,0,0; 0,0,0]) (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [short,mul_apply,Fin.sum_univ_succ]))
    have K := entries (h (!![0,0,0; 0,0,0; 0,1,0]) (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [short,mul_apply,Fin.sum_univ_succ]))
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ] at H K e
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num <;> grind
  · intro x
    refine ⟨_,poly short (x 0) (x 1) 0,?_⟩
    intro i
    fin_cases i <;> norm_num [short]

theorem certificate :
    finrank ℚ (twice scalarT) = 1 ∧ finrank ℚ (twice diagonalT) = 2 ∧
    finrank ℚ (twice shift) = 3 ∧ finrank ℚ (twice short) = 2 :=
  ⟨one,two,three,four⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Dimensions
