import Arche.Lessons.Astra.LevelsAboveTreatises.LinearAxes

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearBack

open Matrix LinearAxes LinearKept LinearRods
noncomputable section

/-- The eigenvectors supplied for the three distinct eigenvalues form the columns
of an invertible matrix. Comparing with the grain axes gives the change of basis. -/
theorem back (A : Table)
    (h : ∀ t : ℝ, t = 1 ∨ t = 2 ∨ t = 6 → ∃ p : Vec, p ≠ 0 ∧ A *ᵥ p = t • p) :
    ∃ P : Table, IsUnit P ∧ A = P * M * P⁻¹ := by
  let d : Vec := ![6,2,1]
  have hi : Function.Injective d := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [d]
  have hev (i : Fin 3) := h (d i) (by fin_cases i <;> simp [d])
  choose f hn hf using hev
  let Q : Table := Matrix.of fun i j => f j i
  have hq : IsUnit Q := by
    rw [← linearIndependent_col_iff_isUnit]
    change LinearIndependent ℝ f
    apply Module.End.eigenvectors_linearIndependent' A.mulVecLin d hi
    intro i
    exact ⟨Module.End.mem_eigenspace_iff.mpr (hf i), hn i⟩
  have aq : A * Q = Q * diagonal d := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (hf j) i
  have ha := isUnit_iff_ne_zero.mpr coordinates.1
  let P := Q * axes⁻¹
  have hp : IsUnit P := hq.mul (isUnit_iff_exists_inv.mpr ⟨axes, nonsing_inv_mul axes ha⟩)
  have pa : P * axes = Q := nonsing_inv_mul_cancel_right axes Q ha
  have eq : A * P = P * M := by
    calc
      _ = A * P * axes * axes⁻¹ := (mul_nonsing_inv_cancel_right axes _ ha).symm
      _ = P * M * axes * axes⁻¹ := by
        rw [Matrix.mul_assoc A P axes, pa, aq, Matrix.mul_assoc P M axes, ← coordinates.2.1,
          ← Matrix.mul_assoc P axes, pa]
      _ = _ := mul_nonsing_inv_cancel_right axes _ ha
  refine ⟨P,hp,?_⟩
  rw [← eq, mul_nonsing_inv_cancel_right _ _ (P.isUnit_iff_isUnit_det.mp hp)]

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearBack
