import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Coins

abbrev Pair := Bool × Bool

def error (b : Bool) : ℚ := if b then 1 else -1
def avg (x : Pair) : ℚ := (error x.1 + error x.2)/2
def diff (x : Pair) : ℚ := error x.1 - error x.2

def mean (f : Pair → ℚ) : ℚ :=
  (f (true,true) + f (true,false) + f (false,true) + f (false,false)) / 4

def agree (x : Pair) : ℚ := if diff x = 0 then 1 else 0
def given (e : Pair → ℚ) := mean (fun x => agree x * e x) / mean e

theorem three_coins :
    mean agree = 1/2 ∧
    mean (fun x => if |avg x| = 1 then 1 else 0) = 1/2 ∧
    given (fun x => if |avg x| = 1 then 1 else 0) = 1 ∧
    mean (fun x => if avg x = 0 then 1 else 0) = 1/2 ∧
    given (fun x => if avg x = 0 then 1 else 0) = 0 ∧
    mean (fun x => avg x * diff x) - mean avg * mean diff = 0 ∧
    (∀ x, (avg x = 0 ↔ diff x ≠ 0) ∧ (|avg x| = 1 ↔ diff x = 0)) ∧
    ∀ (m : ℝ) (x : Pair), (m + error x.1 + (m + error x.2))/2 = m + avg x ∧
      m + error x.1 - (m + error x.2) = diff x := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try solve | norm_num [mean,given,agree,avg,diff,error]
  · intro m x
    unfold avg diff
    push_cast
    constructor <;> ring

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Coins

