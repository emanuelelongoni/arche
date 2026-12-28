import Mathlib

namespace Arche.Lessons.Astra.ClaimsExchange1.Slices
open Set Filter MeasureTheory
noncomputable section

abbrev Rect (a b c d : ℝ) := Icc a b ×ˢ Icc c d

/-- A finite tree of rectangular cuts. Each leaf has oscillation < ε. -/
inductive Cut (f : ℝ → ℝ → ℝ) (ε : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop where
| small {a b c d} (ab : a ≤ b) (cd : c ≤ d)
    (osc : ∀ p ∈ Rect a b c d, ∀ q ∈ Rect a b c d,
      dist (Function.uncurry f p) (Function.uncurry f q) < ε) : Cut f ε a b c d
| vert {a b c d m} : Cut f ε a m c d → Cut f ε m b c d → Cut f ε a b c d
| horiz {a b c d m} : Cut f ε a b c m → Cut f ε a b m d → Cut f ε a b c d

variable {f : ℝ → ℝ → ℝ} {ε a b c d : ℝ}

#check Metric.uniformContinuousOn_iff
#check Prod.dist_eq
#check Real.dist_eq
#check IsCompact.uniformContinuousOn_of_continuous
#check IsCompact.uniformContinuousOn_of_continuousOn
#check exists_pow_lt_of_lt_one
#check pow_unbounded_of_one_lt
#check ContinuousOn.comp_continuous
#check ContinuousOn.comp_continuousOn
#check ContinuousOn.comp
#check Set.MapsTo
#check le_of_forall_pos_le_mul
#check intervalIntegral.integral_symm

