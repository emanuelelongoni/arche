import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Arrive

theorem certificate {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : ℕ → X → ℝ) (f : X → ℝ) :
    Continuous f ∧ TendstoUniformly F f atTop ↔
      ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) →
        Tendsto (fun n => F n (u n)) atTop (𝓝 (f x)) := by
  classical
  refine ⟨fun h _ _ hu => h.2.tendsto_comp h.1.continuousAt hu, fun h => ?_⟩
  have joint (x : X) :
      Tendsto (fun p : ℕ × X => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
    refine tendsto_of_subseq_tendsto fun u hu => ?_
    obtain ⟨φ, hφ, hψ⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hu)
    let ψ : ℕ → ℕ := fun k => (u (φ k)).1
    let y : ℕ → X := fun k => (u (φ k)).2
    have hy : Tendsto y atTop (𝓝 x) := (tendsto_snd.comp hu).comp hφ.tendsto_atTop
    let z := Function.extend ψ y (fun _ => x)
    have hz : Tendsto z atTop (𝓝 x) := by
      refine Metric.tendsto_atTop.mpr fun ε he => ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy ε he
      refine ⟨ψ N, fun n hn => ?_⟩
      by_cases hn' : ∃ k, ψ k = n
      · obtain ⟨k, rfl⟩ := hn'
        rw [show z (ψ k) = y k from hψ.injective.extend_apply _ _ _]
        exact hN k (hψ.le_iff_le.mp hn)
      · simp [z, hn', he]
    refine ⟨φ, ((h z x hz).comp hψ.tendsto_atTop).congr' ?_⟩
    filter_upwards with n
    change F (ψ n) (z (ψ n)) = F (ψ n) (y n)
    rw [show z (ψ n) = y n from hψ.injective.extend_apply _ _ _]
  have cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff'.mpr fun ε he => ?_
    obtain ⟨P,hP,Q,hQ,hb⟩ := eventually_prod_iff.mp
      ((joint x).eventually (Metric.ball_mem_nhds _ (half_pos he)))
    filter_upwards [hQ] with y hy
    have pt := h (fun _ => y) y tendsto_const_nhds
    obtain ⟨n,hn,hn'⟩ := (hP.and (pt.eventually (Metric.ball_mem_nhds _ (half_pos he)))).exists
    exact (dist_triangle_left (f y) (f x) (F n y)).trans_lt
      ((add_lt_add hn' (hb hn hy)).trans_eq (add_halves ε))
  refine ⟨cont, tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
    (Metric.tendstoLocallyUniformly_iff.mpr fun ε he x => ?_)⟩
  obtain ⟨P,hP,Q,hQ,hb⟩ := eventually_prod_iff.mp
    ((joint x).eventually (Metric.ball_mem_nhds _ (half_pos he)))
  refine ⟨{y | Q y ∧ f y ∈ Metric.ball (f x) (ε/2)},
    hQ.and (cont.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos he))), ?_⟩
  filter_upwards [hP] with n hn y hy
  exact (dist_triangle_right _ _ (f x)).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hy.2) (Metric.mem_ball.mp (hb hn hy.1))).trans_eq
      (add_halves ε))

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Arrive
