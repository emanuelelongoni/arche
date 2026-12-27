import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Choices

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def first : M := !![-2, 0; 0, 1]
def second : M := !![0, 1; 2, 0]
def third : M := !![1, 1; 0, 2]
def fourth : M := !![0, -2; 1, 0]
def fifth : M := !![2, 1; 1, 1]

def D : M := !![2, 0; 0, 1]
def swap : M := !![0, 1; 1, 0]
def flip : M := !![-1, 0; 0, 1]

/-- A singular value decomposition with ordered singular values 2 and 1. -/
def twoOne (A : M) : Prop :=
  ∃ U V : M, Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ A = U * D * Vᵀ

lemma consequences {A : M} (h : twoOne A) :
    (Aᵀ * A) 1 1 ≤ 4 ∧ |A.det| = 2 := by
  obtain ⟨U,V,hU,hV,rfl⟩ := h
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have gram : (U * D * Vᵀ)ᵀ * (U * D * Vᵀ) = V * (Dᵀ * D) * Vᵀ := by
    rw [transpose_mul, transpose_transpose, transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, one_mul]
  have dh (B : M) (hb : Bᵀ * B = 1) : |B.det| = 1 := by
    have hd := congrArg Matrix.det hb
    rw [det_mul, det_transpose, det_one] at hd
    nlinarith [sq_abs B.det, abs_nonneg B.det]
  constructor
  · rw [gram]
    have e := congrArg (fun B : M => B 1 1) hVV
    norm_num [D, Matrix.mul_apply, Fin.sum_univ_two] at e ⊢
    nlinarith [sq_nonneg (V 1 1)]
  · rw [det_mul, det_mul, det_transpose, abs_mul, abs_mul, dh U hU, dh V hV]
    norm_num [D, det_fin_two]

theorem two_and_one :
    twoOne first ∧ twoOne second ∧ ¬twoOne third ∧ twoOne fourth ∧ ¬twoOne fifth ∧
    third.det = 2 ∧ (thirdᵀ * third) 1 1 = 5 ∧ 2 < Real.sqrt 5 ∧ fifth.det = 1 := by
  have ht : (thirdᵀ * third) 1 1 = 5 := by
    norm_num [third, Matrix.mul_apply, Fin.sum_univ_two]
  have hf : fifth.det = 1 := by norm_num [fifth, det_fin_two]
  refine ⟨⟨flip, 1, ?_, ?_, ?_⟩, ⟨swap, 1, ?_, ?_, ?_⟩, ?_,
    ⟨flip, swap, ?_, ?_, ?_⟩, ?_, ?_, ht, ?_, hf⟩
  all_goals try
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [flip, swap, first, second, fourth, D, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_two]
  · intro h
    linarith [(consequences h).1]
  · intro h
    have c := (consequences h).2
    norm_num [hf] at c
  · norm_num [third, det_fin_two]
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Choices
