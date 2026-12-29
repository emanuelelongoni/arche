import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.Distance
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0.99; 0.99,1]
noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := !![0.995,0.995; 0.995,0.995]

lemma lower (M : Matrix (Fin 2) (Fin 2) ℝ) (hm : ¬ IsUnit M) : 0.01 ≤ ‖A - M‖ := by
  rw [← Matrix.mulVec_injective_iff_isUnit, Function.Injective] at hm
  push Not at hm
  obtain ⟨x,y,hxy,hne⟩ := hm
  let v := x - y
  have hv : 0 < ‖WithLp.toLp 2 v‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact sub_ne_zero.mpr hne (congrArg WithLp.ofLp hz)
  have he : (A-M) *ᵥ v = A *ᵥ v := by
    rw [Matrix.sub_mulVec, show M *ᵥ v = 0 by rw [show v = x-y by rfl, mulVec_sub,hxy,sub_self],
      sub_zero]
  have h := (A-M).l2_opNorm_mulVec v
  rw [he] at h
  apply le_of_mul_le_mul_right _ hv
  refine le_trans ?_ h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [A, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 0 + v 1)]

theorem certificate : ¬ IsUnit B ∧ ‖A - B‖ = 0.01 ∧
    ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsUnit M → 0.01 ≤ ‖A - M‖ := by
  have hs : ¬ IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    norm_num [B,Matrix.det_fin_two]
  have he : (A-B)ᴴ * (A-B) = (0.01 : ℝ) • (A-B) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,B, Matrix.mul_apply, Fin.sum_univ_two]
  have h := (A-B).l2_opNorm_conjTranspose_mul_self
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 0.01)] at h
  have hp := lower B hs
  exact ⟨hs,(mul_right_cancel₀ (by linarith : ‖A-B‖ ≠ 0) h).symm,lower⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.Distance
