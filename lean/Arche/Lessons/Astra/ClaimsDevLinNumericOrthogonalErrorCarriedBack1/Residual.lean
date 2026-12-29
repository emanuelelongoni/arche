import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Residual

variable {E F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The transformed target is split into the square top block and the remaining rows. -/
theorem certificate (A : E →ₗ[ℝ] F) (G : F →ₗᵢ[ℝ] WithLp 2 (E × D))
    (R : E →ₗ[ℝ] E) (b : F) (c : E) (d : D)
    (hi : Function.Injective A)
    (ha : ∀ x, G (A x) = WithLp.toLp 2 (R x, 0)) (hb : G b = WithLp.toLp 2 (c, d)) :
    (∃ x, ‖b - A x‖ = ‖d‖) ∧
    ∀ x, ‖d‖ ≤ ‖b - A x‖ ∧ (‖b - A x‖ = ‖d‖ ↔ R x = c) ∧
      ((∀ y, ‖b - A x‖ ≤ ‖b - A y‖) ↔ R x = c) := by
  have hr : Function.Injective R := by
    intro x y he
    apply hi
    apply G.injective
    rw [ha, ha, he]
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hr) c
  have sq (x : E) : ‖b - A x‖^2 = ‖c - R x‖^2 + ‖d‖^2 := by
    rw [← G.norm_map, map_sub, ha, hb, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have lo (x : E) : ‖d‖ ≤ ‖b - A x‖ := by
    nlinarith [sq x, sq_nonneg ‖c - R x‖, norm_nonneg (b - A x)]
  have eq (x : E) : ‖b - A x‖ = ‖d‖ ↔ R x = c := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq]
    rw [add_eq_right, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]
  have ez := (eq z).mpr hz
  refine ⟨⟨z, ez⟩, fun x => ⟨lo x, eq x, ?_⟩⟩
  constructor
  · intro hm
    exact (eq x).mp (le_antisymm ((hm z).trans ez.le) (lo x))
  · intro he y
    exact ((eq x).mpr he).le.trans (lo y)

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack1.Residual
