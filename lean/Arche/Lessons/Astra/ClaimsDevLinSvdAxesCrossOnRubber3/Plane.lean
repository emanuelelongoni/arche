import Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber3.Expand
import Arche.Lessons.SingularValues.Existence

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber3.Plane

open scoped RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 2)

theorem certificate (A : Matrix (Fin 2) (Fin 2) ℝ) (v w : V)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪v,w⟫ = 0)
    (hle : ‖A.toEuclideanLin w‖ ≤ ‖A.toEuclideanLin v‖) :
    let f := A.toEuclideanLin
    (⟪f v,f w⟫ = 0 → ∀ u : V, ‖u‖ = 1 → ‖f u‖ ≤ ‖f v‖) ∧
    (⟪f v,f w⟫ ≠ 0 → ∃ u : V, ‖u‖ = 1 ∧ ‖f v‖ < ‖f u‖) := by
  intro f
  constructor
  · intro ho u hu
    obtain ⟨a,b,hab,rfl⟩ := Expand.expand (by simp [V]) v w hv hw h u hu
    have eq : ‖f (a • v + b • w)‖^2 = a^2 * ‖f v‖^2 + b^2 * ‖f w‖^2 := by
      rw [map_add,map_smul,map_smul,← real_inner_self_eq_norm_sq]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,real_inner_comm (f v) (f w),ho]
      simp [norm_smul,mul_pow]
    have hsq := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (f w)) hle 2) (sq_nonneg b)
    change _ ≤ b^2 * ‖f v‖^2 at hsq
    nlinarith only [eq,hsq,congrArg (fun t : ℝ => t * ‖f v‖^2) hab,norm_nonneg (f v)]
  · intro ne
    by_contra! hmax
    apply ne
    refine Arche.Lessons.SingularValues.Existence.tilt (A := f) v hv ?_ w h
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have pos := norm_pos_iff.mpr hz
    have t := hmax (‖z‖⁻¹ • z) (by simp [norm_smul,inv_mul_cancel₀ pos.ne'])
    rw [map_smul,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,inv_mul_le_iff₀ pos] at t
    rwa [mul_comm]
end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber3.Plane
