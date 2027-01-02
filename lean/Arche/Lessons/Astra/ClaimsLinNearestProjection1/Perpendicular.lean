import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinNearestProjection1.Perpendicular

/-- Testing the nearest-point inequality at the first basis vector suffices.
    Independence is unnecessary, since the argument needs only the two unit lengths. -/
theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (b₁ b₂ : V) (h₁ : ‖b₁‖ = 1) (h₂ : ‖b₂‖ = 1)
    (nearest : ∀ v : V, ∀ u ∈ Submodule.span 𝕜 ({b₁, b₂} : Set V),
      ‖v - (inner 𝕜 b₁ v • b₁ + inner 𝕜 b₂ v • b₂)‖ ≤ ‖v - u‖) :
    inner 𝕜 b₂ b₁ = 0 := by
  have h := nearest b₁ b₁ (Submodule.subset_span (by simp))
  rw [inner_self_eq_norm_sq_to_K, h₁, RCLike.ofReal_one, one_pow, one_smul,
    sub_add_cancel_left, norm_neg, norm_smul, h₂, mul_one, sub_self, norm_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

end Arche.Lessons.Astra.ClaimsLinNearestProjection1.Perpendicular
