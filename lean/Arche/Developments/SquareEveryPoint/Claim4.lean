import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.complex.cauchy-riemann.square-every-point`, stated in the
section "Angles" ("Look at a net") and in the section "Sums of powers".

A vertical line is the set of the points `x + iy` with a fixed `x`, a horizontal line the set with a
fixed `y`. The circle with centre `0` and radius `R` is `Metric.sphere 0 R`.
-/

namespace Arche.Developments.SquareEveryPoint.Claim4

open Complex

/-- The exponential function on `x + iy`. -/
theorem polar (x y : ℝ) : exp (x + y * I) = ((Real.exp x : ℝ) : ℂ) * exp (y * I) := by
  rw [exp_add, ofReal_exp]

/-- The claim `m4`, for every function `E` that is at each point the sum of the series `z^k/k!`. -/
theorem certificate :
    -- the series converges at every point of the plane
    (∀ z : ℂ, Summable fun k : ℕ => z ^ k / (k.factorial : ℂ)) ∧
    ∀ E : ℂ → ℂ, (∀ z, HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (E z)) →
      -- the formula with `x` and `y`
      (∀ x y : ℝ, E (x + y * I) = Real.exp x * (Real.cos y + I * Real.sin y)) ∧
      -- holomorphic on the plane, its own derivative, never `0`
      Differentiable ℂ E ∧ (∀ z, HasDerivAt E (E z) z) ∧ (∀ z, E z ≠ 0) ∧
      -- the vertical line through `x` goes onto the circle with the radius `e^x > 0`
      (∀ x : ℝ, 0 < Real.exp x ∧
        E '' {z | ∃ y : ℝ, z = x + y * I} = Metric.sphere 0 (Real.exp x)) ∧
      -- the horizontal line through `iy` goes onto the ray of direction `e^{iy}` without `0`
      ∀ y : ℝ, E '' {z | ∃ x : ℝ, z = x + y * I} =
        {w | ∃ r : ℝ, 0 < r ∧ w = r * (Real.cos y + I * Real.sin y)} := by
  have series : ∀ z : ℂ, HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (exp z) := by
    intro z
    rw [exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  refine ⟨fun z => (series z).summable, fun E hE => ?_⟩
  obtain rfl : E = exp := funext fun z => (hE z).unique (series z)
  have turn : ∀ y : ℝ, exp (y * I) = Real.cos y + I * Real.sin y := by
    intro y
    rw [exp_mul_I, ofReal_cos, ofReal_sin, mul_comm I]
  refine ⟨fun x y => by rw [polar, turn], differentiable_exp, hasDerivAt_exp, exp_ne_zero,
    fun x => ⟨Real.exp_pos x, ?_⟩, fun y => ?_⟩
  · ext w
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      rw [polar, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        Real.abs_exp]
    · intro hw
      refine ⟨_, ⟨arg w, rfl⟩, ?_⟩
      rw [polar, ← hw, norm_mul_exp_arg_mul_I]
  · ext w
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨Real.exp x, Real.exp_pos x, by rw [polar, turn]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, ⟨Real.log r, rfl⟩, by rw [polar, turn, Real.exp_log hr]⟩

end Arche.Developments.SquareEveryPoint.Claim4
