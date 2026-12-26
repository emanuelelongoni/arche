import Arche.Lessons.First.L2Nearest.Projection

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Nearest

open Arche.Lessons.First.L2Nearest.Projection

theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (U : Submodule 𝕜 V) (v p : V) (hp : p ∈ U) :
    ((∀ u ∈ U, ‖v-p‖ ≤ ‖v-u‖) ↔ ∀ u ∈ U, inner 𝕜 u (v-p) = 0) ∧
    ((∀ u ∈ U, ‖v-p‖ ≤ ‖v-u‖) → ∀ q ∈ U, (∀ u ∈ U, ‖v-q‖ ≤ ‖v-u‖) → q = p) := by
  have orth (h : ∀ u ∈ U, ‖v-p‖ ≤ ‖v-u‖) : v-p ∈ perp U := by
    intro u hu
    change inner 𝕜 u (v-p) = 0
    by_contra hc
    have hu0 : u ≠ 0 := by rintro rfl; simp at hc
    have hd : inner 𝕜 u u ≠ 0 := mt inner_self_eq_zero.mp hu0
    -- Choose t = 1 / ‖u‖² in the page's perturbation.
    let a := inner 𝕜 u (v-p) / inner 𝕜 u u
    have ha : a ≠ 0 := div_ne_zero hc hd
    have e : inner 𝕜 u (v-(p+a • u)) = 0 := by
      rw [← sub_sub, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hd, sub_self]
    have z : br 𝕜 (v-(p+a • u)) (a • u) = 0 := by
      rw [br, inner_smul_left, e, mul_zero]
    have eq := pythagoras z
    rw [show v-(p+a • u)+a • u = v-p by abel] at eq
    have le := pow_le_pow_left₀ (norm_nonneg _) (h _ (U.add_mem hp (U.smul_mem a hu))) 2
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero ha hu0))]
  exact ⟨⟨orth, fun h => (foot_nearest (v := v) hp h).1⟩,
    fun h q hq hmin => (foot_nearest hp (orth h)).2 q hq (hmin p hp)⟩

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Nearest
