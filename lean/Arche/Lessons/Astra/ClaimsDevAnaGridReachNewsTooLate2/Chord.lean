import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Chord

def step (r : ℝ) (v : ℤ → ℝ) (j : ℤ) := (1-r)*v j + r*v (j-1)

def old (j : ℤ) : ℝ := if j = 2 then 8 else if j = 3 then 4 else 0

theorem certificate :
    step (1/4) old 2 = 6 ∧ step (1/4) old 3 = 5 ∧ step (1/4) old 4 = 1 ∧
    (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → step (1/4) old j = 0) ∧
    step (1/4) old 2 + step (1/4) old 3 + step (1/4) old 4 = old 2 + old 3 ∧
    ∀ j, step (1/4) old j < old 2 := by
  have other (j : ℤ) (a : j ≠ 2) (b : j ≠ 3) (c : j ≠ 4) : step (1/4) old j = 0 := by
    simp [step,old,a,b,show j-1 ≠ 2 by omega,show j-1 ≠ 3 by omega]
  refine ⟨?_,?_,?_,other,?_,?_⟩
  · norm_num [step,old]
  · norm_num [step,old]
  · norm_num [step,old]
  · norm_num [step,old]
  intro j
  by_cases a : j = 2
  · norm_num [a,step,old]
  by_cases b : j = 3
  · norm_num [b,step,old]
  by_cases c : j = 4
  · norm_num [c,step,old]
  rw [other j a b c]
  norm_num [old]

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate2.Chord
