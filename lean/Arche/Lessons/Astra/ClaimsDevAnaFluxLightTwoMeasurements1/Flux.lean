import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Flux
noncomputable section
open Filter Topology

/-- Both pieces are oriented by the loop, so outward totals are differences. -/
theorem certificate {ε μ : ℝ} (he : 0 < ε) (_hm : 0 < μ)
    {F G q : ℝ → ℝ} {t i j : ℝ} (hf : DifferentiableAt ℝ F t)
    (hg : DifferentiableAt ℝ G t)
    (flux : ∀ᶠ u in 𝓝 t, F u - G u = q u / ε)
    (current : i - j = -deriv q t) :
    μ*i + ε*μ*deriv F t = μ*j + ε*μ*deriv G t := by
  have d : HasDerivAt q ((deriv F t - deriv G t)*ε) t := by
    apply ((hf.hasDerivAt.sub hg.hasDerivAt).mul_const ε).congr_of_eventuallyEq
    filter_upwards [flux] with u hu
    dsimp
    rw [hu,div_mul_cancel₀ _ he.ne']
  rw [d.deriv] at current
  linear_combination μ * current
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Flux
