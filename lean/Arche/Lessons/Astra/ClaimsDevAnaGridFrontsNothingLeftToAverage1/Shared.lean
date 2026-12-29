import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Shared

noncomputable section

def minmod (a b : ℝ) : ℝ := if a*b ≤ 0 then 0 else if |a| ≤ |b| then a else b

def slope (v : ℤ → ℝ) (j : ℤ) := minmod (v j - v (j-1)) (v (j+1) - v j)

def rule (r : ℝ) (v : ℤ → ℝ) (j : ℤ) :=
  (1-r)*v j + r*v (j-1) - r*(1-r)/2 * (slope v j - slope v (j-1))

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Shared
