import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Bowls

open Matrix
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def energy (A : M) (x : Fin 2 → ℝ) := (x ⬝ᵥ (A *ᵥ x)) / 2
def bowl (A : M) := ∀ x, x ≠ 0 → energy A 0 < energy A x

theorem test (A : M) (h : A.IsHermitian) :
    (bowl A ↔ ∀ i, 0 < h.eigenvalues i) ∧
    (bowl A ↔ 0 < A.trace ∧ 0 < A.det) := by
  have e : bowl A ↔ ∀ i, 0 < h.eigenvalues i := by
    rw [← h.posDef_iff_eigenvalues_pos, posDef_iff_dotProduct_mulVec]
    rw [and_iff_right h]
    simp [bowl, energy]
  refine ⟨e, ?_⟩
  rw [e, h.trace_eq_sum_eigenvalues, h.det_eq_prod_eigenvalues, Fin.sum_univ_two,
    Fin.prod_univ_two, Fin.forall_fin_two]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨add_pos a b, mul_pos a b⟩
  · rintro ⟨a,b⟩
    rcases mul_pos_iff.mp b with c|⟨x,y⟩
    · exact c
    · linarith

theorem which_are_bowls :
    let A : M := !![2,1;1,2]
    let B : M := !![1,2;2,1]
    let C : M := !![1,-2;-2,5]
    let D : M := !![1,1;1,1]
    bowl A ∧ ¬ bowl B ∧ bowl C ∧ ¬ bowl D ∧
    A.det = 3 ∧ B.det = -3 ∧ C.det = 1 ∧ D.det = 0 ∧
    0 < A.trace ∧ 0 < B.trace ∧ 0 < C.trace ∧ 0 < D.trace ∧
    energy B ![1,-1] = -1 ∧ (∀ t : ℝ, energy D ![t,-t] = 0) ∧
    (∀ x, 0 ≤ energy D x) := by
  intro A B C D
  have a : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have b : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have c : C.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have d : D.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  rw [(test A a).2, (test B b).2, (test C c).2, (test D d).2]
  norm_num [A,B,C,D,energy,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two,mulVec,dotProduct]
  intro x
  nlinarith [sq_nonneg (x 0 + x 1)]

end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Bowls
