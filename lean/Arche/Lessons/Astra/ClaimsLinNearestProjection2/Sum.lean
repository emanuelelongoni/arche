import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Sum

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- In the page's convention the displayed inner product is ⟨Rx,x⟩. -/
private lemma projection_sq (R : Submodule 𝕜 V) [R.HasOrthogonalProjection] (x : V) :
    RCLike.re (inner 𝕜 x (R.starProjection x)) = ‖R.starProjection x‖ ^ 2 := by
  have hx := Submodule.starProjection_inner_eq_zero x _ (R.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero] at hx
  rw [hx, inner_self_eq_norm_sq]

/-- A sum of two finite-dimensional orthogonal projections is an orthogonal
projection precisely in the perpendicular case. Its image is then the sum. -/
theorem certificate (U W : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 W] :
    ((∃ (R : Submodule 𝕜 V) (_ : FiniteDimensional 𝕜 R),
      U.starProjection + W.starProjection = R.starProjection) ↔
      ∀ u ∈ U, ∀ w ∈ W, inner 𝕜 w u = 0) ∧
    ((∀ u ∈ U, ∀ w ∈ W, inner 𝕜 w u = 0) →
      U.starProjection + W.starProjection = (U ⊔ W).starProjection) := by
  have sum (h : ∀ u ∈ U, ∀ w ∈ W, inner 𝕜 w u = 0) :
      U.starProjection + W.starProjection = (U ⊔ W).starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    change U.starProjection v + W.starProjection v = (U ⊔ W).starProjection v
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_sup.mpr ⟨_, U.starProjection_apply_mem v, _, W.starProjection_apply_mem v, rfl⟩) ?_
    intro z hz
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    rw [inner_add_right]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : 𝕜))
    · rw [← sub_sub, inner_sub_left, Submodule.starProjection_inner_eq_zero v u hu,
        h u hu _ (W.starProjection_apply_mem v), sub_zero]
    · rw [add_comm (U.starProjection v), ← sub_sub, inner_sub_left,
        Submodule.starProjection_inner_eq_zero v w hw,
        inner_eq_zero_symm.mp (h _ (U.starProjection_apply_mem v) w hw), sub_zero]
  refine ⟨⟨?_, fun h => ⟨U ⊔ W, inferInstance, sum h⟩⟩, sum⟩
  rintro ⟨R, hR, h⟩ x hx w hw
  have he : R.starProjection x = x + W.starProjection x := by
    rw [← h]
    change U.starProjection x + W.starProjection x = _
    rw [Submodule.starProjection_eq_self_iff.mpr hx]
  have hsq : ‖R.starProjection x‖ ^ 2 = ‖x‖ ^ 2 + ‖W.starProjection x‖ ^ 2 := by
    rw [← projection_sq R x, he, inner_add_right, map_add, inner_self_eq_norm_sq, projection_sq]
  have hle := pow_le_pow_left₀ (norm_nonneg _) (R.norm_starProjection_apply_le x) 2
  have hz : W.starProjection x = 0 := norm_eq_zero.mp (by nlinarith)
  have ho := Submodule.starProjection_inner_eq_zero x w hw
  rw [hz, sub_zero] at ho
  exact inner_eq_zero_symm.mp ho

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Sum
