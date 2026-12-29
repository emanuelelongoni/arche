import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Mirror
open scoped RealInnerProductSpace

theorem certificate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v e : E) (he : ‖e‖ = 1) (hv : ¬ ∃ t : ℝ, 0 ≤ t ∧ v = t • e) :
    let w := v - ‖v‖ • e
    ⟪w, w⟫ ≠ 0 ∧ v - (2 * ⟪v, w⟫ / ⟪w, w⟫) • w = ‖v‖ • e := by
  intro w
  have hw : w ≠ 0 := sub_ne_zero.mpr fun h => hv ⟨‖v‖, norm_nonneg _, h⟩
  have hn : ⟪w, w⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have h : ⟪w,w⟫ = 2 * ⟪v,w⟫ := by
    unfold w
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e v, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he]
    ring
  exact ⟨hn, by rw [← h, div_self hn, one_smul, show w = _ from rfl, sub_sub_cancel]⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Mirror
