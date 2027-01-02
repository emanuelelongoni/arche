import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Twice

open Complex
open scoped Real ComplexConjugate
noncomputable section

/-- The second Fourier mode with radius r. -/
def z (r x : ℝ) : ℂ := r * exp (((4 * π * x : ℝ) : ℂ) * I)

def area (f : ℝ → ℂ) := (1/2 : ℝ) * ∫ x in (0 : ℝ)..1, (conj (f x) * deriv f x).im

lemma slope (r x : ℝ) :
    HasDerivAt (z r) (z r x * ((4 * π : ℝ) : ℂ) * I) x := by
  refine (((((hasDerivAt_id' x).const_mul (4 * π)).ofReal_comp.mul_const I).cexp).const_mul
    (r : ℂ)).congr_deriv ?_
  simp only [z, mul_one]
  ring

lemma twice (r : ℝ) : Function.Periodic (z r) (1/2) := by
  intro x
  rw [z, z, show 4 * π * (x + 1/2) = 4 * π * x + 2 * π by ring,
    ofReal_add, add_mul, exp_add, ofReal_mul 2 π, ofReal_ofNat, exp_two_pi_mul_I, mul_one]

theorem certificate {r : ℝ} (hr : 0 < r) :
    Function.Periodic (z r) (1/2) ∧ Function.Periodic (z r) 1 ∧
    Continuous (deriv (z r)) ∧
    (∀ x, ‖z r x‖ = r ∧ ‖deriv (z r) x‖ = 4 * π * r) ∧
    (∫ x in (0 : ℝ)..1, ‖deriv (z r) x‖) = 4 * π * r ∧
    area (z r) = 2 * π * r^2 ∧
    4 * π * area (z r) = (4 * π * r)^2 / 2 := by
  have rad (x : ℝ) : ‖z r x‖ = r := by
    rw [z, norm_mul, norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simp
  have speed (x : ℝ) : ‖deriv (z r) x‖ = 4 * π * r := by
    rw [(slope r x).deriv, norm_mul, norm_mul, rad, norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have integrand (x : ℝ) : (conj (z r x) * deriv (z r) x).im = 4 * π * r^2 := by
    rw [(slope r x).deriv, ← mul_assoc, ← mul_assoc, Complex.conj_mul', rad]
    simp [sq]
    ring
  have ar : area (z r) = 2 * π * r^2 := by
    unfold area
    simp_rw [integrand]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨twice r, ?_, ?_, fun x => ⟨rad x, speed x⟩, ?_, ar, ?_⟩
  · intro x
    rw [show x + 1 = x + 1/2 + 1/2 by ring, twice r, twice r]
  · rw [show deriv (z r) = fun x => z r x * ((4 * π : ℝ) : ℂ) * I from
        funext fun x => (slope r x).deriv]
    unfold z
    fun_prop
  · simp_rw [speed]
    simp
  · rw [ar]
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.Twice
