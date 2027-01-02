import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Motion
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Scale

open Real Set MeasureTheory Filter
open scoped Topology
open Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Shared

lemma kp {A t : ℝ} (a : Good A) (ht : t ∈ Ioo (-1:ℝ) 1) : 0 < K A t := by
  have ha := (lt_sqrt a.1.le).mp a.2
  have h : t^2 < 1 := by nlinarith [ht.1,ht.2]
  apply mul_pos (sq_pos_of_pos a.1)
  nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < 1+t^2+t^4 by positivity),
    mul_pos (sub_pos.mpr h) (show 0 < 1+2*t^2 by positivity)]

lemma scale {A : ℝ} (a : Good A) : g A = fun t => A * f A (A*t) := by
  funext t
  have h := a.1
  unfold g f
  conv_rhs => lhs; rw [← sqrt_sq h.le]
  rw [← sqrt_mul (sq_nonneg A)]
  congr 1
  rw [show V A - V (A*t) = A^2*((1-t^2)*K A t) by unfold V K; ring]
  rw [show 2*(A^2*((1-t^2)*K A t)) = A^2*(2*(1-t^2)*K A t) by ring]
  rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity : A^2 ≠ 0)]

lemma both {A : ℝ} (a : Good A) :
    IntegrableOn (g A) (Ioo (-1:ℝ) 1) ∧ Released A (period A) := by
  obtain ⟨fint,r⟩ := Motion.motion A a
  have h := a.1.ne'
  constructor
  · rw [scale a]
    have i : IntervalIntegrable (fun t => f A (A*t)) volume (-1) 1 := by
      simpa [neg_div,div_self h] using fint.comp_mul_left (c := A)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
      (i.const_mul A)).mono_set Ioo_subset_Ioc_self
  · unfold period
    rw [scale a,intervalIntegral.integral_const_mul,←smul_eq_mul A,
      intervalIntegral.smul_integral_comp_mul_left]
    simpa using r

lemma repr (A : ℝ) : period A = 2 * ∫ t in Ioo (-1:ℝ) 1, g A t := by
  rw [period,intervalIntegral.integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Scale
