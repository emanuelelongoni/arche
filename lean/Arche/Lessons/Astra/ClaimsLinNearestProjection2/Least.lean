import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Least

theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] (v : V) :
    ∃ p ∈ U, ∀ u ∈ U, ‖v-p‖ ≤ ‖v-u‖ := by
  let : ProperSpace U := FiniteDimensional.proper 𝕜 U
  let f : U → ℝ := fun u => ‖v - (u : V)‖
  have hc : Continuous f := (continuous_const.sub continuous_subtypeVal).norm
  have hz : f 0 = ‖v‖ := by simp [f]
  have sub : {u | f u ≤ ‖v‖} ⊆ Metric.closedBall (0 : U) (‖v‖ + ‖v‖) := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(u : V)‖ ≤ _
    have h := norm_sub_le v (v - (u : V))
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add_right hu _)
  have compact := (isCompact_closedBall (0 : U) (‖v‖ + ‖v‖)).of_isClosed_subset
    (isClosed_le hc continuous_const) sub
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn ⟨0,hz.le⟩ hc.continuousOn
  refine ⟨p,p.property,fun u hu => ?_⟩
  let w : U := ⟨u,hu⟩
  exact (le_total (f w) ‖v‖).elim (fun h => hmin h) (fun h => le_trans hp h)

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Least
