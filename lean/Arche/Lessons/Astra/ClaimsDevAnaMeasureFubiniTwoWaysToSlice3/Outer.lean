import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Outer

open Real Set MeasureTheory

theorem cont (b : ℝ) (hb : 0 < b) : Continuous (fun u : ℝ => b/(u^2+b^2)) := by
  have h : Continuous (fun u : ℝ => u^2 + b^2) := by fun_prop
  exact continuous_const.div h (fun u => (show 0 < u^2 + b^2 by positivity).ne')

theorem outer (b x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) :
    (∫ u in Ioc 0 x, b/(u^2+b^2)) = arctan (x/b) := by
  have hd (u : ℝ) : HasDerivAt (fun t => arctan (t/b)) (b/(u^2+b^2)) u := by
    convert ((hasDerivAt_id' u).div_const b).arctan using 1
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((cont b hb).intervalIntegrable _ _), zero_div, arctan_zero, sub_zero]

end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice3.Outer
