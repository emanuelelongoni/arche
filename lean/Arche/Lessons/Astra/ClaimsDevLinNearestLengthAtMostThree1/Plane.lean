import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNearestLengthAtMostThree1.Plane

open scoped RealInnerProductSpace

abbrev Vec := EuclideanSpace ℝ (Fin 2)

noncomputable def det (v w : Vec) := v 0 * w 1 - v 1 * w 0

theorem lagrange (v w : Vec) :
    ⟪v,w⟫^2 + det v w ^ 2 = ‖v‖^2 * ‖w‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, det]
  ring

theorem certificate (v w : Vec) :
    ⟪v,w⟫^2 + det v w ^ 2 = ‖v‖^2 * ‖w‖^2 ∧
    (w ≠ 0 → let r := v - (⟪v,w⟫ / ⟪w,w⟫) • w
             ‖r‖^2 * ‖w‖^2 = det v w ^ 2) := by
  refine ⟨lagrange v w, ?_⟩
  intro hw r
  have pos : ⟪w,w⟫ ≠ 0 := by simpa using hw
  have orth : ⟪r,w⟫ = 0 := by
    unfold r
    rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ pos, sub_self]
  have d : det r w = det v w := by
    simp [r, det]
    ring
  rw [← lagrange, orth, d, zero_pow (by decide : 2 ≠ 0), zero_add]

end Arche.Lessons.Astra.ClaimsDevLinNearestLengthAtMostThree1.Plane
