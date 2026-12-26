import Mathlib

open MeasureTheory Filter Topology
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.Parameter

theorem parameter {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {J : Set ℝ} (ho : IsOpen J) (hc : Convex ℝ J)
    {f : ℝ → X → ℂ} (hm : ∀ t ∈ J, Measurable (f t))
    {g : X → ℝ} (hg : Integrable g μ) :
    ((∀ᵐ x ∂μ, ContinuousOn (fun s => f s x) J ∧ ∀ s ∈ J, ‖f s x‖ ≤ g x) →
      ContinuousOn (fun t => ∫ x, f t x ∂μ) J) ∧
    ((∀ t ∈ J, Integrable (f t) μ) →
      (∀ᵐ x ∂μ, ∀ s ∈ J, DifferentiableAt ℝ (fun u => f u x) s ∧
        ‖deriv (fun u => f u x) s‖ ≤ g x) →
      ∀ t ∈ J, HasDerivAt (fun s => ∫ x, f s x ∂μ)
        (∫ x, deriv (fun s => f s x) t ∂μ) t) := by
  constructor
  · intro h t ht
    exact tendsto_integral_filter_of_dominated_convergence (F := f) g
      (eventually_mem_nhdsWithin.mono fun s hs => (hm s hs).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun s hs => h.mono fun x hx => hx.2 s hs)
      hg (h.mono fun x hx => hx.1 t ht)
  intro hi h t ht
  rw [hasDerivAt_iff_tendsto_slope]
  let q := fun s x => slope (fun u => f u x) t s
  have he : ∀ᶠ s in 𝓝[≠] t, s ∈ J := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ht)
  have lim : Tendsto (fun s => ∫ x, q s x ∂μ) (𝓝[≠] t)
      (𝓝 (∫ x, deriv (fun s => f s x) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := q) g ?_ ?_ hg ?_
    · filter_upwards [he] with s hs
      simp only [q, slope_def_module]
      exact ((hi s hs).sub (hi t ht)).aestronglyMeasurable.const_smul _
    · filter_upwards [he, self_mem_nhdsWithin] with s hs hne
      filter_upwards [h] with x hx
      rw [show q s x = (s - t)⁻¹ • (f s x - f t x) from slope_def_module _ _ _,
        norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), mul_comm]
      exact hc.norm_image_sub_le_of_norm_deriv_le (fun u hu => (hx u hu).1)
        (fun u hu => (hx u hu).2) ht hs
    · exact h.mono fun x hx => hasDerivAt_iff_tendsto_slope.mp (hx t ht).1.hasDerivAt
  apply lim.congr'
  filter_upwards [he] with s hs
  simp only [q, slope_def_module, integral_smul, integral_sub (hi s hs) (hi t ht)]

end Arche.Lessons.Astra.AnaIntegrateAnalysis1.Parameter
