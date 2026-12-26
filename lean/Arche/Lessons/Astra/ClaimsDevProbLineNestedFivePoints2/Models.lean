import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Models

def ratio (n r₀ r old new : ℚ) : ℚ := ((old-new)/(r-r₀))/(new/(n-r))

def residual (u v : ℚ) := (0-u)^2 + (1-u)^2 + (2-u)^2 +
    ((2-v)^2 + (3-v)^2 + (4-v)^2)

theorem quotients :
    ratio 8 1 2 20 12 = 4 ∧ ratio 10 1 4 30 12 = 3 ∧
    (0+1+2 : ℚ)/3 = 1 ∧ (2+3+4 : ℚ)/3 = 3 ∧ (0+1+2+2+3+4 : ℚ)/6 = 2 ∧
    (∀ u v : ℚ, residual u v = 4 + 3*(u-1)^2 + 3*(v-3)^2) ∧
    (∀ t : ℚ, residual t t = 10 + 6*(t-2)^2) ∧
    residual 2 2 = 10 ∧ residual 1 3 = 4 ∧
    ratio 6 1 2 (residual 2 2) (residual 1 3) = 6 := by
  norm_num [ratio, residual]
  constructor <;> intros <;> ring

def repaired (old r variance : ℚ) := old + 2*r*variance

theorem repair :
    repaired 30 2 1.5 = 36 ∧ repaired 25 3 1.5 = 34 ∧ repaired 21 6 1.5 = 39 ∧
    repaired 25 3 1.5 < repaired 30 2 1.5 ∧ repaired 25 3 1.5 < repaired 21 6 1.5 := by
  norm_num [repaired]

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Models
