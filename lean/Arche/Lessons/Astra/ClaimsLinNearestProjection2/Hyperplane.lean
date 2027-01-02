import Arche.Lessons.First.L2Nearest.Projection

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Hyperplane

open Arche.Lessons.First.L2Nearest.Projection

theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v w : V) (hw : w ≠ 0) (c : 𝕜) :
    let nearest := fun p : V => inner 𝕜 w p = c ∧
      ∀ x : V, inner 𝕜 w x = c → ‖v-p‖ ≤ ‖v-x‖
    (∃! p, nearest p) ∧ ∀ p, nearest p → ‖v-p‖ = ‖inner 𝕜 w v - c‖ / ‖w‖ := by
  intro nearest
  let t := (inner 𝕜 w v - c) / inner 𝕜 w w
  let p := v - t • w
  have hd : inner 𝕜 w w ≠ 0 := mt inner_self_eq_zero.mp hw
  have hp : inner 𝕜 w p = c := by
    unfold p t
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hd, sub_sub_cancel]
  have E (x : V) (hx : inner 𝕜 w x = c) : ‖v-x‖^2 = ‖v-p‖^2 + ‖p-x‖^2 := by
    have z : br 𝕜 (p-x) (v-p) = 0 := by
      rw [br, show v-p = t • w from sub_sub_cancel _ _, inner_smul_left,
        inner_sub_right, hp, hx, sub_self, mul_zero]
    rw [add_comm, ← pythagoras z, show p-x+(v-p) = v-x by abel]
  have good : nearest p := by
    refine ⟨hp, fun x hx => le_of_sq_le_sq ?_ (norm_nonneg _)⟩
    rw [E x hx]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have uniq (q : V) (hq : nearest q) : q = p := by
    have le := pow_le_pow_left₀ (norm_nonneg _) (hq.2 p hp) 2
    by_contra hn
    linarith [E q hq.1, sq_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hn))]
  refine ⟨⟨p,good,uniq⟩, fun q hq => ?_⟩
  rw [uniq q hq, show v-p = t • w from sub_sub_cancel _ _, norm_smul]
  unfold t
  rw [norm_div, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm]
  have hn := norm_ne_zero_iff.mpr hw
  field_simp

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Hyperplane
