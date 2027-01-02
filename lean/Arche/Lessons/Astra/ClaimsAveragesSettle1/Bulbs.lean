import Arche.Lessons.Processes.Renewal
namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Bulbs
open Set
noncomputable section
open MeasureTheory ProbabilityTheory Filter Arche.Lessons.Processes Shared
open scoped Topology

theorem certificate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (h : Times P T) (finite : Integrable (T 0) P) :
    0 < (∫ ω, T 0 ω ∂P) ∧
    ∀ᵐ ω ∂P, (∀ t : ℝ, {n | 1 ≤ n ∧ arrival (fun i => T i ω) n ≤ t}.Finite) ∧
      Tendsto (fun t : ℝ => count (fun i => T i ω) t / t) atTop (𝓝 (1/(∫ w, T 0 w ∂P))) := by
  have pos : 0 < ∫ ω, T 0 ω ∂P := (h.mean_cut_pos one_pos).trans_le
    (integral_mono (h.integrable_cut one_pos) finite (fun _ => min_le_left _ _))
  refine ⟨pos, ?_⟩
  filter_upwards [h.good, h.strong_law finite] with ω g l
  refine ⟨fun t => ?_, by rw [one_div]; exact Renewal.limit_finite g pos l⟩
  obtain ⟨k,hk⟩ := (g.2.eventually_gt_atTop t).exists_forall_of_atTop
  exact (Set.finite_lt_nat k).subset fun n hn => lt_of_not_ge fun e => (hk n e).not_ge hn.2
end
end Arche.Lessons.Astra.ClaimsAveragesSettle1.Bulbs
