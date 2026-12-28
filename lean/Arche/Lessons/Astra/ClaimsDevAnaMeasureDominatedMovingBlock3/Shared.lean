import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Shared
open scoped ENNReal
noncomputable section

/-- Index zero is the first block, with base 1. -/
def moving (a b : ℝ) (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ico ((n:ℝ)+1) ((n:ℝ)+1+((n:ℝ)+1)^b)) (fun _ => ((n:ℝ)+1)^a)

def fixed (a b : ℝ) (n : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo (0:ℝ) (((n:ℝ)+1)^b)) (fun _ => ((n:ℝ)+1)^a)

/-- The roof may take the value infinity. -/
def roof (f : ℕ → ℝ → ℝ) (x : ℝ) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (f n x)

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock3.Shared
