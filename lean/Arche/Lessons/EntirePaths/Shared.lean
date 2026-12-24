import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace Arche.Lessons.EntirePaths.Shared

/-- `ana.complex.continuation`: an analytic continuation of `f` along `γ`. It assigns to each `t`
the open disc `D t` with the centre `γ t` and the radius `r t`, and the function `F t`, of which
only the values on `D t` count. "Near `c`" is equality on a neighbourhood of `c`, and "there is
`δ > 0` such that for all `s` with `|s - t| < δ`" is "for all `s` near `t`". -/
structure Continuation (f : ℂ → ℂ) (γ : I → ℂ) (F : I → ℂ → ℂ) (r : I → ℝ) : Prop where
  pos : ∀ t, 0 < r t
  hol : ∀ t, DifferentiableOn ℂ (F t) (ball (γ t) (r t))
  start : F 0 =ᶠ[𝓝 (γ 0)] f
  near : ∀ t, ∀ᶠ s in 𝓝 t, γ s ∈ ball (γ t) (r t) ∧ F s =ᶠ[𝓝 (γ s)] F t

end Arche.Lessons.EntirePaths.Shared
