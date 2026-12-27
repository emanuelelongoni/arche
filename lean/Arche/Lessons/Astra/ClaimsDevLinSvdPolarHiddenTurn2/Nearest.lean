import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Nearest

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℝ
noncomputable section

def A : M := !![3, 0; 0, -1/2]
def U : M := !![1, 0; 0, -1]
def P : M := !![3, 0; 0, 1/2]
def swap : M := !![0, 1; 1, 0]

def cost (Q : M) : ℝ := ∑ i, ∑ j, (A i j - Q i j)^2

lemma global_minimum (Q : M) (h : Qᵀ * Q = 1) :
    17/4 ≤ cost Q ∧ (cost Q = 17/4 ↔ Q = U) := by
  have c₀ := congrArg (fun B : M => B 0 0) h
  have c₁ := congrArg (fun B : M => B 1 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at c₀ c₁
  have gap : cost Q - 17/4 =
      3 * ((Q 0 0 - 1)^2 + (Q 1 0)^2) + ((Q 1 1 + 1)^2 + (Q 0 1)^2)/2 := by
    simp [cost, A, Fin.sum_univ_two]
    linear_combination -2 * c₀ + c₁ / 2
  constructor
  · rw [← sub_nonneg, gap]
    positivity
  constructor
  · intro eq
    rw [eq, sub_self] at gap
    have v : (Q 0 0 - 1)^2 = 0 ∧ (Q 1 0)^2 = 0 ∧ (Q 1 1 + 1)^2 = 0 ∧ (Q 0 1)^2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (Q 0 0 - 1), sq_nonneg (Q 1 0),
        sq_nonneg (Q 1 1 + 1), sq_nonneg (Q 0 1)]
    simp only [sq_eq_zero_iff, sub_eq_zero, add_eq_zero_iff_eq_neg] at v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, v]
  · rintro rfl
    norm_num [cost, A, U, Fin.sum_univ_two]

theorem nearest_orthogonal :
    A = U * P ∧ Uᵀ * U = 1 ∧ U.det = -1 ∧ cost U = 17/4 ∧
    cost 1 = 25/4 ∧ cost (-1) = 65/4 ∧ cost swap = 45/4 ∧
    ∀ Q : M, Qᵀ * Q = 1 → 17/4 ≤ cost Q ∧ (cost Q = 17/4 ↔ Q = U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, global_minimum⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, U, P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  all_goals norm_num [U, A, swap, cost, Matrix.one_apply, Fin.sum_univ_two, det_fin_two]

end
end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn2.Nearest
