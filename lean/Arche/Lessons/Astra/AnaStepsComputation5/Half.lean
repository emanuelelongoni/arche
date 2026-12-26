import Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Gap

namespace Arche.Lessons.Astra.AnaStepsComputation5.Half

theorem half (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 500000) :
    (1+1/(n:ℝ))^n < (1+1/10+(1/10)^2/2+(1/10)^3/6+(1/10)^4/24:ℝ)^10 := by
  have gap := ClaimsDevAnaStepsOrderTwoAndAHalf1.Gap.certificate n hn hm
  calc
    _ < (2.7182818286 : ℝ) - 1/470000 := by linarith [Real.exp_one_lt_d9]
    _ < _ := by norm_num

end Arche.Lessons.Astra.AnaStepsComputation5.Half
