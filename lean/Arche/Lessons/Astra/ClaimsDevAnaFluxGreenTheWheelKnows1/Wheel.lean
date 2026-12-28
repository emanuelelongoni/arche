import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Wheel
set_option autoImplicit false

/-- Coordinate form at any point of differentiability of J = (x,y) and θ. -/
theorem calculation (x y θ : ℝ → ℝ) (b t : ℝ) (hx : DifferentiableAt ℝ x t)
    (hy : DifferentiableAt ℝ y t) (hθ : DifferentiableAt ℝ θ t) :
    let c := fun s => cos (θ s)
    let d := fun s => sin (θ s)
    let p := fun s => x s + b * c s
    let q := fun s => y s + b * d s
    (p t * deriv q t - q t * deriv p t) / 2 =
      (x t * deriv y t - y t * deriv x t) / 2 +
      b * (deriv x t * (-d t) + deriv y t * c t) / 2 +
      b * (x t * c t + y t * d t) * deriv θ t / 2 + b^2 * deriv θ t / 2 ∧
    deriv (fun s => x s * (-d s) + y s * c s) t =
      deriv x t * (-d t) + deriv y t * c t -
        (x t * c t + y t * d t) * deriv θ t := by
  dsimp only
  constructor
  · erw [(hx.hasDerivAt.add (hθ.hasDerivAt.cos.const_mul b)).deriv,
      (hy.hasDerivAt.add (hθ.hasDerivAt.sin.const_mul b)).deriv]
    linear_combination b^2 * deriv θ t / 2 * sin_sq_add_cos_sq (θ t)
  · erw [((hx.hasDerivAt.mul hθ.hasDerivAt.sin.neg).add
      (hy.hasDerivAt.mul hθ.hasDerivAt.cos)).deriv]
    simp only [Pi.neg_apply]
    ring

/-- Only the nonvanishing of b is needed in addition to the two length equations. -/
theorem pole (x y u v a b c : ℝ) (hJ : x^2 + y^2 = a^2)
    (he : u^2 + v^2 = 1) (hb : b ≠ 0) :
    (x + b*u)^2 + (y + b*v)^2 = a^2 + b^2 - 2*b*c ↔
      (x + c*u)*u + (y + c*v)*v = 0 := by
  have eq : (x + b*u)^2 + (y + b*v)^2 - (a^2 + b^2 - 2*b*c) =
      2*b*((x + c*u)*u + (y + c*v)*v) := by
    linear_combination hJ + (b^2 - 2*b*c) * he
  rw [← sub_eq_zero, eq, mul_eq_zero]
  simp [hb]

end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows1.Wheel
