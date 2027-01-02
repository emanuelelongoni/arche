import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseSymmetricFourCorners1.Polynomial

noncomputable def f (z : ℝ × ℝ) : ℝ := z.1 * z.2 + z.1 ^ 2 * z.2

/-- Claim m10. The corner identity even holds for zero steps. -/
theorem certificate :
    (∀ h k : ℝ, f (h, k) - f (h, 0) - f (0, k) + f (0, 0) = h * k * (1 + h)) ∧
    HasDerivAt (fun y => deriv (fun x => f (x, y)) 0) 1 0 ∧
    HasDerivAt (fun x => deriv (fun y => f (x, y)) 0) 1 0 ∧
    Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) := by
  have smooth : ContDiff ℝ (1 + 1) f := by unfold f; fun_prop
  refine ⟨fun h k => ?_, ?_, ?_, (contDiff_succ_iff_fderiv.mp smooth).1,
    (contDiff_succ_iff_fderiv.mp smooth).2.2.differentiable one_ne_zero⟩
  · unfold f
    ring
  · have dx (y : ℝ) : deriv (fun x => f (x, y)) 0 = y := by
      have d := hasDerivAt_id' (0 : ℝ)
      simpa [f] using ((d.mul_const y).fun_add ((d.fun_pow 2).mul_const y)).deriv
    simp_rw [dx]
    exact hasDerivAt_id' _
  · have dy (x : ℝ) : deriv (fun y => f (x, y)) 0 = x + x ^ 2 := by
      have d := hasDerivAt_id' (0 : ℝ)
      simpa [f] using ((d.const_mul x).fun_add (d.const_mul (x ^ 2))).deriv
    simp_rw [dy]
    have d := hasDerivAt_id' (0 : ℝ)
    simpa using d.fun_add (d.fun_pow 2)

end Arche.Lessons.Astra.ClaimsDevAnaLineariseSymmetricFourCorners1.Polynomial
