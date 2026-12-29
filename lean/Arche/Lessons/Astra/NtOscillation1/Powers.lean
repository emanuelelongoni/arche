import Arche.Lessons.Astra.NtOscillation1.Shared

namespace Arche.Lessons.Astra.NtOscillation1.Powers
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Landau Chebyshev

/-- ψ(exp(u/2)) accounts for every even exponent. The remainder contains
only powers of odd exponent at least three. -/
def oddPowers (u : ℝ) :=
  psi (Real.exp u) - theta (Real.exp u) - psi (Real.exp (u/2))

private lemma pwr (u n : ℝ) :
    Real.exp u ^ n⁻¹ = Real.exp (u/n) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_eq_mul_inv]

theorem oddBound (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ oddPowers u ∧ oddPowers u ≤ 2 * (Real.log 4 + 4) * Real.exp (u/3) := by
  have a := psi_sub_theta_ge_psi_add_psi_add_psi (Real.exp_pos u).le
  have b := psi_sub_theta_le_psi_add_psi_add_psi (Real.exp u)
  simp only [pwr] at a b
  unfold oddPowers
  constructor
  · linarith [psi_nonneg (Real.exp (u/3)), psi_nonneg (Real.exp (u/7))]
  · have c := psi_mono (Real.exp_le_exp.mpr (show u/5 ≤ u/3 by linarith))
    linarith [psi_le_const_mul_self (Real.exp_pos (u/3)).le]

private lemma oddMeas : Measurable oddPowers :=
  ((psi_mono.measurable.comp Real.measurable_exp).sub
    (theta_mono.measurable.comp Real.measurable_exp)).sub
    (psi_mono.measurable.comp (by fun_prop))

/-- The extra min term implements the lower endpoint 2 in li. -/
def correction (u : ℝ) := min (Real.exp u) 2 - oddPowers u

lemma conv {z : ℂ} (h : -(1/6) < z.re) : Conv (tilt correction) z := by
  have hm : Measurable correction := (Real.measurable_exp.min measurable_const).sub oddMeas
  apply expBound (r := tilt correction) (hm.mul (by fun_prop))
    (C := 2 + 2 * (Real.log 4 + 4)) _ h
  intro u hu
  obtain ⟨hl, hh⟩ := oddBound u hu
  have b : |correction u| ≤ (2 + 2 * (Real.log 4 + 4)) * Real.exp (u/3) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (le_min (Real.exp_pos u).le (by norm_num)), abs_of_nonneg hl, add_mul]
    exact add_le_add ((min_le_right _ _).trans (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_exp_iff.mpr (by linarith)))) hh
  rw [tilt, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

def square (u : ℝ) := Mellin.err 1 (u/2)

lemma square_conv {z : ℂ} (hz : 0 < z.re) : Conv square z := by
  have hm : Measurable square := by
    unfold square Mellin.err
    exact ((psi_mono.measurable.comp (by fun_prop)).sub (by fun_prop)).mul (by fun_prop)
  refine expBound hm (C := Real.log 4 + 4 + 1) ?_ hz
  intro u _
  rw [square, Mellin.err, abs_mul, abs_of_pos (Real.exp_pos _), zero_mul,
    Real.exp_zero, mul_one, neg_mul, one_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (psi_nonneg _), abs_of_pos (Real.exp_pos _)]
  linarith [psi_le_const_mul_self (Real.exp_pos (u/2)).le]

lemma square_eq {z : ℂ} (hz : 0 < z.re) :
    laplace square z = 2 * Regular.H (2 * shift z) := by
  have ht := (Mellin.transform (a := 1) (z := 2*z) (by simp; linarith)).2
  rw [← Regular.eqH (by simp; linarith)] at ht
  have he : kernel square z = fun u : ℝ => kernel (Mellin.err 1) (2*z) ((1/2)*u) := by
    funext u
    rw [kernel, square, kernel, show (1/2:ℝ)*u = u/2 by ring, ofReal_div, ofReal_ofNat]
    ring_nf
  unfold laplace at ht ⊢
  rw [he, integral_Ici_eq_integral_Ioi, integral_comp_mul_left_Ioi _ 0 (by norm_num : (0:ℝ)<1/2),
    mul_zero, ← integral_Ici_eq_integral_Ioi, ht, Complex.real_smul]
  push_cast
  unfold shift
  push_cast
  ring_nf
end
end Arche.Lessons.Astra.NtOscillation1.Powers
