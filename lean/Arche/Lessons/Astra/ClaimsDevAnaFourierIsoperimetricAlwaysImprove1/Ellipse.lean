import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Ellipse

open Real
open Complex (I)

private lemma coordinates (x : ℝ) :
    2 * Complex.exp (2 * π * I * x) + Complex.exp (-2 * π * I * x) =
      ↑(3 * cos (2 * π * x)) + ↑(sin (2 * π * x)) * I := by
  rw [show 2 * π * I * x = ↑(2 * π * x) * I by push_cast; ring,
    show -2 * π * I * x = ↑(-(2 * π * x)) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, cos_neg, sin_neg]
  push_cast
  ring

theorem certificate (a b : ℝ) :
    (∃ x : ℝ, 2 * Complex.exp (2 * π * I * x) + Complex.exp (-2 * π * I * x) =
      (a : ℂ) + b * I) ↔ (a/3)^2 + b^2 = 1 := by
  simp_rw [coordinates]
  constructor
  · rintro ⟨x, e⟩
    have hr := congrArg Complex.re e
    have hi := congrArg Complex.im e
    simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add] at hr hi
    rw [← hr, ← hi]
    convert Real.cos_sq_add_sin_sq (2 * π * x) using 1
    ring
  · intro h
    let z : ℂ := ⟨a/3, b⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change √(a/3 * (a/3) + b*b) = 1
      rw [← sq, ← sq, h, Real.sqrt_one]
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
    refine ⟨z.arg / (2 * π), ?_⟩
    rw [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), Complex.cos_arg hn,
      Complex.sin_arg, hz, div_one, div_one]
    rw [show 3 * z.re = a by change 3 * (a/3) = a; ring]

end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Ellipse
