import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Film
set_option autoImplicit false

/-- Reversing time changes the sign of the velocity term. -/
theorem certificate (m k : ℝ) (F x : ℝ → ℝ)
    (hx : Differentiable ℝ x) (hv : Differentiable ℝ (deriv x))
    (law : ∀ t, m * deriv (deriv x) t = F (x t) - k * deriv x t) :
    let y := fun t => x (-t)
    Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
      ∀ t, m * deriv (deriv y) t = F (y t) + k * deriv y t := by
  let y := fun t => x (-t)
  have hy (t : ℝ) : HasDerivAt y (-deriv x (-t)) t := by
    simpa [y, Function.comp_def] using
      (hx (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg
  have hdy (t : ℝ) : HasDerivAt (deriv y) (deriv (deriv x) (-t)) t := by
    rw [show deriv y = fun s => -deriv x (-s) by funext s; exact (hy s).deriv]
    simpa [Function.comp_def] using!
      ((hv (-t)).hasDerivAt.comp t (hasDerivAt_id' t).neg).neg
  refine ⟨fun t => (hy t).differentiableAt, fun t => (hdy t).differentiableAt, ?_⟩
  intro t
  change m * deriv (deriv y) t = F (x (-t)) + k * deriv y t
  rw [(hdy t).deriv, (hy t).deriv, law, mul_neg, sub_eq_add_neg]

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir1.Film
