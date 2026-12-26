import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Midpoint

theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v p q m : V) (d : ℝ) (hne : p ≠ q) (hp : ‖v-p‖ = d) (hq : ‖v-q‖ = d)
    (hm : m + m = p + q) :
    ‖v-m‖^2 + ‖m-p‖^2 = d^2 ∧ ‖v-m‖ < d := by
  have H := parallelogram_law_with_norm 𝕜 (v-m) (m-p)
  rw [show v-m+(m-p) = v-p by abel,
      show v-m-(m-p) = v-q by rw [show v-m-(m-p) = v-(m+m)+p by abel, hm]; abel,
      hp, hq] at H
  have ne : m ≠ p := by
    rintro rfl
    exact hne (add_left_cancel hm)
  exact ⟨by linarith, by nlinarith [norm_nonneg (v-p), sq_pos_of_pos (norm_sub_pos_iff.mpr ne)]⟩

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Midpoint
