import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Rotation

open Module Submodule
open scoped InnerProductSpace

/-- Reflection in a line in three dimensions negates the two perpendicular
directions, hence is the orientation-preserving half turn about the line. -/
theorem certificate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : finrank ℝ E = 3) (x v : E) (hx : x ≠ 0)
    (fixed : ∀ R : E ≃ₗᵢ[ℝ] E, LinearMap.det R.toLinearMap = 1 → R x = x → R v = v) :
    ∃ c : ℝ, c • x = v := by
  let L : Submodule ℝ E := ℝ ∙ x
  have one : finrank ℝ L = 1 := finrank_span_singleton hx
  have two : finrank ℝ Lᗮ = 2 := by
    have := L.finrank_add_finrank_orthogonal
    omega
  have det : LinearMap.det L.reflection.toLinearMap = 1 := by
    rw [det_reflection, two]
    norm_num
  exact mem_span_singleton.mp ((L.reflection_eq_self_iff v).mp
    (fixed L.reflection det (reflection_mem_subspace_eq_self (mem_span_singleton_self x))))

end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Rotation
