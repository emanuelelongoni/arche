import Mathlib

open Filter Topology Set Metric Function
noncomputable section
namespace Arche.Lessons.MeasureTheory.ClosedGraph
variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y]

/-- ana.measure.closed-graph.proof. Project the complete graph onto its first coordinate. -/
theorem closedGraph (T : X →ₗ[𝕜] Y)
    (h : ∀ (u : ℕ → X) x y, Tendsto u atTop (𝓝 x) →
      Tendsto (T ∘ u) atTop (𝓝 y) → y = T x) : Continuous T := by
  have hc : IsClosed (T.graph : Set (X × Y)) := by
    apply IsSeqClosed.isClosed
    intro u z hu hz
    have e : T ∘ (fun i => (u i).1) = fun i => (u i).2 :=
      funext fun i => Eq.symm (hu i)
    exact h _ _ _ hz.fst_nhds (by rw [e]; exact hz.snd_nhds)
  let : CompleteSpace T.graph := hc.completeSpace_coe
  let π : T.graph →L[𝕜] X :=
    (ContinuousLinearMap.fst 𝕜 X Y).comp T.graph.subtypeL
  have onto : Surjective π := fun x => ⟨⟨(x,T x), rfl⟩, rfl⟩
  have inj : Injective π := by
    intro a b hab
    change a.val.1 = b.val.1 at hab
    exact Subtype.ext (Prod.ext hab (((T.mem_graph_iff _).mp a.property).trans
      ((congrArg T hab).trans ((T.mem_graph_iff _).mp b.property).symm)))
  obtain ⟨C, _, bound⟩ := π.exists_preimage_norm_le onto
  have sumBound (x : X) : ‖x‖ + ‖T x‖ ≤ 2*C*‖x‖ := by
    obtain ⟨z,hz,hb⟩ := bound x
    have ez : z = ⟨(x,T x), rfl⟩ := inj hz
    rw [ez] at hb
    change max ‖x‖ ‖T x‖ ≤ C * ‖x‖ at hb
    linarith [(max_le_iff.mp hb).1,(max_le_iff.mp hb).2]
  exact (T.mkContinuous (2*C) fun x => by linarith [sumBound x, norm_nonneg x]).continuous

end Arche.Lessons.MeasureTheory.ClosedGraph
