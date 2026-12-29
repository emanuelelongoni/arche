import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll1.Odds

theorem certificate :
    ((60 : ℝ) / 30) / (40 / 70) = 7 / 2 ∧
    ((60 : ℝ) / 299970) / (40 / 699930) = 7 / 2 ∧
    ((60 : ℝ) / 90) / (40 / 110) = 11 / 6 ∧
    ((60 : ℝ) / 300030) / (40 / 699970) = 69997 / 20002 ∧
    3.49 < ((60 : ℝ) / 300030) / (40 / 699970) ∧
    ((60 : ℝ) / 300030) / (40 / 699970) < 3.5 ∧
    (60 : ℝ) / 30 = 9999 * (60 / 299970) ∧
    (40 : ℝ) / 70 = 9999 * (40 / 699930) := by
  norm_num

end Arche.Lessons.Astra.ClaimsDevProbFamiliesTwoClassesHalfAreIll1.Odds
