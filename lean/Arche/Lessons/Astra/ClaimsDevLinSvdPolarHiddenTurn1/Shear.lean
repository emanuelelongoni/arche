import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Shear

open Matrix
noncomputable section

def S : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;0,1]
def P : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 5)⁻¹ • !![2,1;1,3]
def U : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 5)⁻¹ • !![2,1;-1,2]

theorem m1 : Pᵀ = P ∧ (∃ h : P.IsHermitian, ∀ i, 0 < h.eigenvalues i) ∧
    P ^ 2 = Sᵀ * S ∧ Uᵀ * U = 1 ∧ S = U * P := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have pos : 0 < Real.sqrt 5 := by positivity
  have sym : Pᵀ = P := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h : P.IsHermitian := by simpa [IsHermitian] using sym
  have d : P.det = 1 := by
    simp [P, det_fin_two]
    field_simp
    nlinarith
  have t : 0 < P.trace := by
    simp [P, trace, Fin.sum_univ_two]
    positivity
  rw [h.det_eq_prod_eigenvalues] at d
  rw [h.trace_eq_sum_eigenvalues] at t
  simp [Fin.prod_univ_two] at d
  simp [Fin.sum_univ_two] at t
  have ev : ∀ i, 0 < h.eigenvalues i := by
    rcases mul_pos_iff.mp (show 0 < h.eigenvalues 0 * h.eigenvalues 1 by linarith) with a|a
    · intro i
      fin_cases i
      · exact a.1
      · exact a.2
    · linarith [a.1,a.2]
  refine ⟨sym, ⟨h, ev⟩, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, S, P, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp <;> nlinarith
end

end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Shear
