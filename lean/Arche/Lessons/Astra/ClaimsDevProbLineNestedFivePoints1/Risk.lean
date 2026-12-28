import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Risk
open Module
open scoped RealInnerProductSpace

/-- The extra fitted vector lies in the larger space, hence is perpendicular
to its residual. The true mean need not belong to either space. -/
theorem nested {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W₀ W : Submodule ℝ E) (sub : W₀ ≤ W)
    (m : E) (s : ℝ) :
    let n : ℝ := finrank ℝ E
    let r₀ : ℝ := finrank ℝ W₀
    let r : ℝ := finrank ℝ W
    let p₀ := W₀.starProjection m
    let p := W.starProjection m
    ‖m - p₀‖ ^ 2 = ‖m - p‖ ^ 2 + ‖p - p₀‖ ^ 2 ∧
    (‖m - p₀‖ ^ 2 + (n + r₀) * s ^ 2 < ‖m - p‖ ^ 2 + (n + r) * s ^ 2 ↔
      ‖p - p₀‖ ^ 2 < (r - r₀) * s ^ 2) := by
  intro n r₀ r p₀ p
  have inside : p - p₀ ∈ W :=
    W.sub_mem (W.starProjection_apply_mem m) (sub (W₀.starProjection_apply_mem m))
  have ortho : ⟪p - p₀, m - p⟫ = 0 :=
    (W.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal m) _ inside
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ortho
  rw [show p - p₀ + (m - p) = m - p₀ by abel] at e
  simp only [← sq] at e
  exact ⟨e.trans (add_comm _ _), by constructor <;> intro h <;> linarith⟩

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Risk
