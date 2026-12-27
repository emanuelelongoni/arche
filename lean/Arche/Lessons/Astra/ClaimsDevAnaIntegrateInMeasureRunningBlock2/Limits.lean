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

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Limits
