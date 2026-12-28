import Mathlib
import Arche.Lessons.ExplicitFormula.Formula

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Primitive

open Arche.Lessons.ExplicitFormula.Zeros
open MeasureTheory intervalIntegral

private lemma power {z : ℂ} (hz : z.re = 1/2) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (z+1)‖ = x * Real.sqrt x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re, hz,
    Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow, mul_comm]

private lemma one_zero {z : ℂ} (hz : z.re = 1/2) {x : ℝ} (hx : 2 ≤ x) :
    ‖∫ t in (2:ℝ)..x, (ord z : ℂ) * ((t : ℂ) ^ z / z)‖ ≤
      ((ord z : ℝ) / ‖z‖^2) * (2*x*Real.sqrt x) := by
  have hx' : 0 < x := by linarith
  have hz' : 0 < ‖z‖ := by linarith [Complex.re_le_norm z]
  have hle : ‖z‖ ≤ ‖z+1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, hz]
    nlinarith
  have sub : ‖(x:ℂ) ^ (z+1) - ((2:ℝ):ℂ) ^ (z+1)‖ ≤ 2*x*Real.sqrt x := by
    apply (norm_sub_le _ _).trans
    rw [power hz hx', power hz (by norm_num), mul_assoc, two_mul (x * Real.sqrt x)]
    gcongr
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_cpow (Or.inl (by linarith : -1 < z.re)),
    norm_mul, Complex.norm_natCast, norm_div, norm_div]
  calc
    _ ≤ (ord z : ℝ) * (2*x*Real.sqrt x / ‖z‖ / ‖z‖) := by gcongr
    _ = _ := by ring

/-- Integrating once supplies a second denominator, uniformly in the cutoff. -/
theorem bound (rh : ∀ z ∈ strip, z.re = 1/2) (C : ℝ) (_hC : 0 < C)
    (h : ∀ T : ℝ, ∑ z ∈ box T, (ord z : ℝ) / ‖z‖^2 ≤ C) :
    ∀ x : ℝ, 2 ≤ x → ∀ T : ℝ, ‖∫ t in (2:ℝ)..x, ∑ ρ ∈ box T,
      (ord ρ : ℂ) * ((t : ℂ) ^ ρ / ρ)‖ ≤ (2*C) * x * Real.sqrt x := by
  intro x hx T
  have hρ (ρ) (hr : ρ ∈ box T) := rh ρ (memBox.mp hr).1
  have hint (ρ) (hr : ρ ∈ box T) :
      IntervalIntegrable (fun t : ℝ => (ord ρ : ℂ) * ((t:ℂ)^ρ / ρ)) volume 2 x :=
    ((intervalIntegrable_cpow' (by linarith [hρ ρ hr] : -1 < ρ.re)).div_const ρ).const_mul _
  rw [integral_finsetSum hint]
  have hx' : 0 < x := by linarith
  calc
    _ ≤ ∑ ρ ∈ box T, ((ord ρ : ℝ) / ‖ρ‖^2) * (2*x*Real.sqrt x) :=
      norm_sum_le_of_le _ fun ρ hr => one_zero (hρ ρ hr) hx
    _ ≤ C * (2*x*Real.sqrt x) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h T) (by positivity)
    _ = _ := by ring

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Primitive
