import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Corners
noncomputable section
open Matrix
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def d₁ (A : M) := A 0 0
def d₂ (A : M) := A 0 0 * A 1 1 - A 0 1 * A 1 0

/- The coordinates Px complete squares in the original variables x. -/
set_option maxHeartbeats 1200000 in
lemma pivots (A : M) (s : A.IsSymm) (h : d₁ A ≠ 0) (k : d₂ A ≠ 0) :
    ∃ P : M, P.det = 1 ∧
      A = Pᵀ * diagonal ![d₁ A, d₂ A / d₁ A, A.det / d₂ A] * P := by
  refine ⟨!![1,A 0 1 / d₁ A,A 0 2 / d₁ A;
    0,1,(d₁ A * A 1 2 - A 0 1 * A 0 2) / d₂ A; 0,0,1], by simp [det_fin_three], ?_⟩
  have u : A 1 0 = A 0 1 := s.apply 0 1
  have v : A 2 0 = A 0 2 := s.apply 0 2
  have w : A 2 1 = A 1 2 := s.apply 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, transpose_apply, diagonal_apply] <;> simp <;>
    try field_simp
  all_goals simp [d₁,d₂,det_fin_three,u,v,w] <;> ring

lemma positive (A : M) (s : A.IsSymm) (h : 0 < d₁ A) (k : 0 < d₂ A)
    (l : 0 < A.det) : A.PosDef := by
  obtain ⟨P,hP,e⟩ := pivots A s h.ne' k.ne'
  have hd : (diagonal ![d₁ A, d₂ A / d₁ A, A.det / d₂ A]).PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact h
    · exact div_pos k h
    · exact div_pos l k
  rw [e]
  simpa using hd.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero (by rw [hP]; norm_num : P.det ≠ 0))

theorem what_follows :
    (∀ A : M, A.IsSymm → 0 < d₁ A → 0 < d₂ A → 0 < A.det → ∀ i, 0 < A i i) ∧
    (∃ A : M, A.IsSymm ∧ d₁ A = -1 ∧ d₂ A = -1 ∧ A.det = 1 ∧ ¬A.PosDef) ∧
    (∀ A : M, A.IsSymm → d₁ A = 2 → d₂ A = -2 → A.det = -6 →
      ∃ P : M, P.det = 1 ∧ A = Pᵀ * diagonal ![2,-1,3] * P) ∧
    (∃ A : M, A.IsSymm ∧ d₁ A = 0 ∧ d₂ A = 0 ∧ A.det = 0 ∧
      ∃ x : Fin 3 → ℝ, x ⬝ᵥ (A *ᵥ x) < 0) := by
  refine ⟨fun A s h k l _ => (positive A s h k l).diag_pos, ?_, ?_, ?_⟩
  · refine ⟨diagonal ![-1,1,-1], by simp [IsSymm], rfl, ?_, ?_, ?_⟩
    · norm_num [d₂,diagonal_apply]
    · norm_num [det_fin_three,diagonal_apply]
    · intro h
      have bad : 0 < (diagonal ![-1,1,-1] : M) 0 0 := h.diag_pos
      norm_num at bad
  · intro A s h k l
    obtain ⟨P,p,e⟩ := pivots A s (by rw [h]; norm_num) (by rw [k]; norm_num)
    refine ⟨P,p,?_⟩
    norm_num [h,k,l] at e
    exact e
  · refine ⟨diagonal ![0,-1,0], by simp [IsSymm], rfl, ?_, ?_, ![0,1,0], ?_⟩
    · norm_num [d₂,diagonal_apply]
    · norm_num [det_fin_three,diagonal_apply]
    · norm_num [dotProduct,mulVec,Fin.sum_univ_succ,diagonal_apply]

end
end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Corners
