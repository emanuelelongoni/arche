import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Ellipse
set_option autoImplicit false

open intervalIntegral

/-- Two line integrals along the same parametrized ellipse. -/
theorem certificate (a b : ℝ) :
    let x := fun t => a * cos t
    let y := fun t => b * sin t
    (∫ t in 0..2*π, (x t * deriv y t - y t * deriv x t) / 2) = π*a*b ∧
    (∫ t in 0..2*π, 3*y t * deriv x t + 5*x t * deriv y t) = 2*π*a*b := by
  dsimp only
  constructor
  · have eq (t : ℝ) :
        (a * cos t * deriv (fun s => b * sin s) t -
        b * sin t * deriv (fun s => a * cos s) t) / 2 = a*b/2 := by
      rw [((hasDerivAt_sin t).const_mul b).deriv, ((hasDerivAt_cos t).const_mul a).deriv]
      linear_combination a*b/2 * sin_sq_add_cos_sq t
    simp_rw [eq]
    rw [integral_const, smul_eq_mul]
    ring
  · have eq (t : ℝ) :
        3*(b * sin t) * deriv (fun s => a * cos s) t +
        5*(a * cos t) * deriv (fun s => b * sin s) t =
        5*a*b * cos t ^ 2 - 3*a*b * sin t ^ 2 := by
      rw [((hasDerivAt_sin t).const_mul b).deriv, ((hasDerivAt_cos t).const_mul a).deriv]
      ring
    simp_rw [eq]
    rw [integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul,
      integral_const_mul, integral_cos_sq, integral_sin_sq, sin_two_pi, sin_zero]
    ring

end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Ellipse
