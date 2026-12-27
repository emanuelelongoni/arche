import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSpectralNormalRowAndColumn1.Normal

open Matrix Module.End

theorem certificate (a b c d : ℝ) :
    let T := !![a,b;c,d]
    (Tᵀ * T = T * Tᵀ ↔ b = c ∨ a = d ∧ b = -c) ∧
    (a = d → b = -c → b ≠ 0 → ∀ μ : ℝ, ¬ HasEigenvalue T.mulVecLin μ) := by
  intro T
  constructor
  · constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
      simp [T, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
      by_cases eq : b = c
      · exact Or.inl eq
      have hdiag : (a-d)*(b-c) = 0 := by linarith
      have hoff : (b+c)*(b-c) = 0 := by nlinarith
      exact Or.inr ⟨sub_eq_zero.mp ((mul_eq_zero.mp hdiag).resolve_right (sub_ne_zero.mpr eq)),
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hoff).resolve_right (sub_ne_zero.mpr eq))⟩
    · rintro (rfl | ⟨rfl,rfl⟩) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro had hbc hb μ he
    rw [hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, charpoly_fin_two] at he
    simp [Polynomial.IsRoot, T, trace, Fin.sum_univ_two, det_fin_two, ← had, ← neg_eq_iff_eq_neg.mpr hbc] at he
    nlinarith [sq_nonneg (μ-a), sq_pos_of_ne_zero hb]

end Arche.Lessons.Astra.ClaimsDevLinSpectralNormalRowAndColumn1.Normal
