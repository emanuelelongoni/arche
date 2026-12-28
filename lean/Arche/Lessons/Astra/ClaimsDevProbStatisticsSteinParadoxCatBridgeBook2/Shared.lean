import Mathlib
import Arche.Lessons.Statistics.SteinParadox

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Shared
open MeasureTheory Arche.Lessons.Statistics.SteinParadox
noncomputable section

abbrev V := Fin 3 → ℝ
def axis (t : ℝ) : V := ![t,0,0]
abbrev μ (t : ℝ) := law (axis t) 1
def U (t : ℝ) := ∫ x, 1 / nsq x ∂μ t
def H (t : ℝ) := ∫ x, h x 0 ∂μ t

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Shared
