import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Real Set

namespace Arche.Developments.UnderTheBell.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.integral.gaussian.under-the-bell`: the two integrals of
the section "The rules, read backwards".
-/

/-- The claim `m2`, with the steps of the text. -/
theorem certificate :
    -- by parts, with `u = x` and `v = -cos x`
    ∫ x in (0 : ℝ)..π, x * sin x = π + ∫ x in (0 : ℝ)..π, cos x ∧
    ∫ x in (0 : ℝ)..π, x * sin x = π ∧
    -- with the new variable `t = x²`
    ∫ x in (0 : ℝ)..1, x * exp (x ^ 2) = 1 / 2 * ∫ t in (0 : ℝ)..1, exp t ∧
    ∫ x in (0 : ℝ)..1, x * exp (x ^ 2) = (exp 1 - 1) / 2 := by
  have a : ∫ x in (0 : ℝ)..π, x * sin x = π + ∫ x in (0 : ℝ)..π, cos x := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
      (u := fun x : ℝ => x) (u' := fun _ => 1) (v := fun x => -cos x) (v' := sin)
      (fun x _ => hasDerivAt_id' x)
      (fun x _ => by simpa using! (hasDerivAt_cos x).neg)
      (by simp) (continuous_sin.intervalIntegrable _ _)
    rw [h]
    simp
  have b : ∫ x in (0 : ℝ)..1, x * exp (x ^ 2) = 1 / 2 * ∫ t in (0 : ℝ)..1, exp t := by
    have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (f := fun x : ℝ => x ^ 2) (f' := fun x => 2 * x) (g := exp)
      (fun x _ => by simpa using hasDerivAt_pow 2 x) (by fun_prop) (by fun_prop)
    norm_num only at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    simp only [Function.comp]
    ring
  refine ⟨a, by rw [a]; simp, b, ?_⟩
  rw [b, integral_exp, exp_zero]
  ring

end Arche.Developments.UnderTheBell.Claim2
