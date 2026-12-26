import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Lengths

/-- The page's bracket is linear in its first slot, hence the reversed arguments to inner. -/
theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (U : Submodule 𝕜 V) [U.HasOrthogonalProjection] (v : V)
    (hv : ‖v‖ = 13) (hp : ‖U.starProjection v‖ = 5) :
    ‖v - U.starProjection v‖ = 12 ∧ inner 𝕜 (U.starProjection v) v = 25 := by
  constructor
  · have h := U.norm_sq_eq_add_norm_sq_starProjection v
    rw [hv, hp, Submodule.starProjection_orthogonal_val] at h
    nlinarith [norm_nonneg (v - U.starProjection v)]
  · have h : inner 𝕜 (U.starProjection v) (v - U.starProjection v) = 0 :=
      inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero v _ (U.starProjection_apply_mem v))
    rw [inner_sub_right, sub_eq_zero, inner_self_eq_norm_sq_to_K, hp] at h
    rw [h, RCLike.ofReal_ofNat]
    norm_num

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Lengths
