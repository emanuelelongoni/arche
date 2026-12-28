import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Evaluation
open MeasureTheory Set Real
noncomputable section

open Filter Topology

def z (y x : ℝ) := if x ≤ y then (1-y)*x else y*(1-x)

theorem certificate (y : ℝ) (hy : 0 < y) (hy' : y < 1)
    (u : ℝ → ℝ) (h : AbsolutelyContinuousOnInterval u 0 1)
    (h0 : u 0 = 0) (h1 : u 1 = 0) :
    (∫ x in (0:ℝ)..1, deriv u x * deriv (z y) x) = u y := by
  have a : AbsolutelyContinuousOnInterval u 0 y := h.mono (by
    rw [uIcc_of_le hy.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hy'.le)
  have b : AbsolutelyContinuousOnInterval u y 1 := h.mono (by
    rw [uIcc_of_le hy'.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left hy.le)
  let F := fun x => deriv u x * deriv (z y) x
  have left : EqOn (fun x => deriv u x * (1-y)) F (uIoo 0 y) := by
    rw [uIoo_of_le hy.le]
    intro x hx
    have e : z y =ᶠ[𝓝 x] (fun t => (1-y)*t) := by
      filter_upwards [gt_mem_nhds hx.2] with t ht using ite_eq_left (le_of_lt ht)
    have d := ((hasDerivAt_id' x).const_mul (1-y)).congr_of_eventuallyEq e
    simp only [F, d.deriv, mul_one]
  have right : EqOn (fun x => deriv u x * (-y)) F (uIoo y 1) := by
    rw [uIoo_of_le hy'.le]
    intro x hx
    have e : z y =ᶠ[𝓝 x] (fun t => y*(1-t)) := by
      filter_upwards [lt_mem_nhds hx.1] with t ht using ite_eq_right (not_le.mpr ht)
    have d := (((hasDerivAt_id' x).const_sub 1).const_mul y).congr_of_eventuallyEq e
    simp [F, d.deriv]
  change (∫ x in (0:ℝ)..1, F x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((a.intervalIntegrable_deriv.mul_const (1-y)).congr_uIoo left)
    ((b.intervalIntegrable_deriv.mul_const (-y)).congr_uIoo right),
    intervalIntegral.integral_congr_uIoo left.symm, intervalIntegral.integral_congr_uIoo right.symm,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    a.integral_deriv_eq_sub, b.integral_deriv_eq_sub,h0,h1]
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Evaluation
