import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Limits
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem two_limits (u : ℕ → X → ℝ) (f g : X → ℝ)
    (mean : Tendsto (fun n => eLpNorm (u n - f) 1 μ) atTop (𝓝 0))
    (pt : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (g x))) : f =ᵐ[μ] g := by
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero mean).exists_seq_tendsto_ae
  filter_upwards [pt,h] with x hx hy
  exact tendsto_nhds_unique hy (hx.comp hs.tendsto_atTop)

theorem squares [IsFiniteMeasure μ] (u : ℕ → X → ℝ)
    (hu : ∀ n, AEStronglyMeasurable (fun x => |u n x|) μ)
    (sq : ∀ n, Integrable (fun x => |u n x| ^ 2) μ)
    (bound : ∀ n, ∫ x, |u n x| ^ 2 ∂μ ≤ 1)
    (pt : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |u n x| ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let M := (ε/2)⁻¹
  have hm : 0 < M := by unfold M; positivity
  let v (n : ℕ) (x : X) := min |u n x| M
  have hv (n) : AEStronglyMeasurable (v n) μ := ((hu n).aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have top (n) : ∀ᵐ x ∂μ, ‖v n x‖ ≤ M := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hm.le)]
    exact min_le_right _ _
  have cv : Tendsto (fun n => ∫ x, v n x ∂μ) atTop (𝓝 0) := by
    have lim : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 0) := by
      filter_upwards [pt] with x h
      simpa [v, min_eq_left hm.le] using h.abs.min (tendsto_const_nhds (x := M))
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
      (fun _ => M) hv (integrable_const _) top lim
  filter_upwards [cv.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hvn : Integrable (v n) μ := (integrable_const M).mono' (hv n) (top n)
  have H : (∫ x, |u n x| ∂μ) ≤ ∫ x, v n x + (ε/2) * |u n x|^2 ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hvn.add
      ((sq n).const_mul _)) (ae_of_all _ fun x => ?_)
    change |u n x| ≤ min |u n x| M + (ε/2) * |u n x|^2
    rcases le_total |u n x| M with h|h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      have h' := (inv_le_iff_one_le_mul₀ (show 0 < ε/2 by positivity)).mp h
      nlinarith [mul_le_mul_of_nonneg_right h' (abs_nonneg (u n x))]
  rw [integral_add hvn ((sq n).const_mul _), integral_const_mul] at H
  linarith [mul_le_mul_of_nonneg_left (bound n) (show 0 ≤ ε/2 by positivity)]

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Limits
