import Arche.Lessons.Astra.NtOscillation1.Transform

namespace Arche.Lessons.Astra.NtOscillation1.Derivative
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Powers Transform Arche.Lessons.Astra.NtOscillation1.Count Landau Regular
set_option maxHeartbeats 600000

def cutoff (u : ℝ) := min (Real.exp u) 2

lemma cutoff_conv {z : ℂ} (hz : -(1/6) < z.re) : Conv (tilt cutoff) z := by
  refine expBound (r := tilt cutoff) (C := 2) (a := -(1/2))
    (((Real.measurable_exp.min measurable_const)).mul (by fun_prop)) ?_ (by linarith)
  intro u _
  rw [tilt, abs_mul, abs_of_nonneg (show 0 ≤ cutoff u from le_min (Real.exp_pos _).le (by norm_num)),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le

private lemma cutoff_eq {z : ℂ} (h : 1/2 < z.re) :
    let s := shift z
    laplace (tilt cutoff) z = 1/(s-1) - (2:ℂ)^(1-s)/(s*(s-1)) := by
  intro s
  have hs : 1 < s.re := by simp [s]; linarith
  have hs0 : s ≠ 0 := nz (zero_lt_one.trans hs)
  have hs1 : s ≠ 1 := fun e => by simp [e] at hs
  have hn : (-s).re < 0 := by simp; linarith
  let L := Real.log 2
  have l : 0 ≤ L := Real.log_nonneg (by norm_num)
  let f := kernel (tilt cutoff) z
  have hi : IntegrableOn f (Ici 0) := cutoff_conv (by linarith)
  have lo : (∫ u in Ico 0 L, f u) = (exp ((1-s) * L) - 1)/(1-s) := by
    rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le l]
    have eq : EqOn f (fun u : ℝ => exp ((1-s)*u)) (uIcc 0 L) := by
      rw [uIcc_of_le l]
      intro u hu
      have hx : Real.exp u ≤ 2 := (Real.exp_le_exp.mpr hu.2).trans_eq (Real.exp_log (by norm_num))
      simp only [f, Shared.ker, cutoff, min_eq_left hx, ofReal_exp, ← exp_add, s]
      ring_nf
    rw [intervalIntegral.integral_congr eq, integral_exp_mul_complex (sub_ne_zero.mpr hs1.symm),
      ofReal_zero, mul_zero, exp_zero]
  have up : (∫ u in Ici L, f u) = 2 * exp (-s * L) / s := by
    have eq : EqOn f (fun u : ℝ => 2 * exp (-s * u)) (Ici L) := by
      intro u hu
      rw [show f u = _ from Shared.ker cutoff z u, cutoff, min_eq_right
        ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp hu), ofReal_ofNat]
    rw [setIntegral_congr_fun measurableSet_Ici eq, integral_const_mul, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi hn, neg_div_neg_eq, mul_div_assoc]
  have eq : exp ((1-s) * L) = (2:ℂ)^(1-s) := by
    rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ)≠0)]
    simp [L, ofReal_log (by norm_num : (0:ℝ) ≤ 2), mul_comm]
  have extra : 2 * exp (-s * L) = exp ((1-s) * L) := by
    have two : exp (L:ℂ) = 2 := by rw [← ofReal_exp, Real.exp_log (by norm_num), ofReal_ofNat]
    rw [← two, ← exp_add]
    ring_nf
  change (∫ u in Ici 0, f u) = _
  rw [← Ico_union_Ici_eq_Ici l, setIntegral_union (s := Ico 0 L) (t := Ici L)
    (disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂) measurableSet_Ici
      (hi.mono_set Ico_subset_Ici_self) (hi.mono_set (Ici_subset_Ici.mpr l)), lo, up, extra, eq]
  have hs' := sub_ne_zero.mpr hs1
  rw [show 1-s = -(s-1) by ring]
  field_simp
  ring

/-- The absolutely convergent remainder, in the translated variable z=s−1/2.
Removing the cutoff leaves precisely the odd prime powers of exponent ≥ 3. -/
def D (z : ℂ) := shift z * (laplace (tilt cutoff) z - laplace (tilt correction) z)

lemma dD {z : ℂ} (h : -(1/6) < z.re) : DifferentiableAt ℂ D z :=
  (ds z).differentiableAt.mul (((da (fun _ hw => cutoff_conv hw) h).2.differentiableAt).sub
    ((da (fun _ hw => Powers.conv hw) h).2.differentiableAt))

/-- The two formulas from Step 3. -/
theorem step3 {z : ℂ} (h : 1/2 < z.re) :
    let s := shift z
    Conv k z ∧ laplace k z = F z / s^2 - deriv F z / s ∧
    deriv F z = deriv riemannZeta s / riemannZeta s -
      deriv riemannZeta (2*s) / riemannZeta (2*s) + (2:ℂ)^(1-s)/(s-1) + D z := by
  intro s
  have hs : 1 < s.re := by simp [s]; linarith
  have hs2 : 1 < (2*s).re := by simp; linarith
  have hs0 : s ≠ 0 := nz (zero_lt_one.trans hs)
  have hs1 : s ≠ 1 := fun e => by simp [e] at hs
  have h2 : 2*s ≠ 1 := fun e => by simp [e] at hs2
  have a := riemannZeta_ne_zero_of_one_lt_re hs
  have a' := riemannZeta_ne_zero_of_one_lt_re hs2
  refine ⟨(initial h).1, ?_, ?_⟩
  · rw [(derivative (fun _ hw => init hw) h).deriv, F]
    change laplace k z = s * laplace b z / s^2 - (laplace b z - s * laplace k z) / s
    field_simp
    ring
  · rw [(dF h).deriv, Q, Transform.C, D, cutoff_eq h]
    change -s * (H s + (laplace (tilt correction) z - 2*H (2*s) - 1/z)) =
      _ + s * (1/(s-1) - (2:ℂ)^(1-s)/(s*(s-1)) - laplace (tilt correction) z)
    rw [eqH hs, eqH hs2, show 1 / z = 2 / (2*s-1) by
      have e : 2*s-1 = 2*z := by unfold s shift; push_cast; ring
      rw [e]; field_simp]
    have hm := sub_ne_zero.mpr hs1
    have hm' := sub_ne_zero.mpr h2
    field_simp
    ring
end
end Arche.Lessons.Astra.NtOscillation1.Derivative
