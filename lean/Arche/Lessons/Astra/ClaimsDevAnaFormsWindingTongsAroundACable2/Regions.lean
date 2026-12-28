import Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Positive
import Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Negative
namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Regions
open Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Positive

theorem certificate :
    AllExact ℂ Set.univ ∧ ¬ AllExact ℂ {z | z ≠ 0} ∧
    AllExact (ℂ × ℝ) {z | z ≠ 0} ∧ ¬ AllExact (ℂ × ℝ) {z | z.1 ≠ 0} :=
  ⟨positive.1, Negative.negative.1, positive.2, Negative.negative.2⟩

end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Regions
