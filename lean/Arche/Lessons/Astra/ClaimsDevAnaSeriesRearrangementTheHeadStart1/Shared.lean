import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Shared

noncomputable def a (k : ℕ) : ℝ := (-1:ℝ)^k / Real.sqrt ((k:ℝ)+1)

example : a 0 = 1 := by norm_num [a]

end Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Shared
