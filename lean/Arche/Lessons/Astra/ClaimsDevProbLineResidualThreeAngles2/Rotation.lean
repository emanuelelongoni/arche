import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Rotation

open scoped InnerProductSpace

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))

theorem rotate (k : ℕ) : ∃ U : E k ≃ₗᵢ[ℝ] E k, ∀ z : E k,
    (∑ i, U z i) = Real.sqrt (k+1 : ℝ) * z 0 ∧
    (∑ i, (U z i)^2) = (z 0)^2 + ∑ j : Fin k, (z j.succ)^2 := by
  let v : E k := EuclideanSpace.single 0 (Real.sqrt (k+1 : ℝ))
  let w : E k := WithLp.toLp 2 (fun _ => 1)
  have he : ‖v‖ = ‖w‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq w]
    simp [v, w, Real.sq_sqrt (show (0 : ℝ) ≤ k + 1 by positivity)]
  let U := Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hw : U v = w := Submodule.reflection_sub he
  refine ⟨U, fun z => ⟨?_, ?_⟩⟩
  · have h := U.inner_map_map v z
    rw [hw, EuclideanSpace.inner_single_left] at h
    simpa [w, PiLp.inner_apply] using h
  · rw [← EuclideanSpace.real_norm_sq_eq, U.norm_map, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Rotation
