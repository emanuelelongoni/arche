import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Fourier
open Complex MeasureTheory
open scoped Real
noncomputable section

def corner (x : ℝ) : ℂ := ↑|x/π - 1|
private lemma pi_ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

private def slope (z : ℂ) (x : ℝ) := cexp (z*x) * ((x:ℂ)/π - 1)

private lemma split (j : ℤ) (F : ℝ → ℂ)
    (hF : ∀ x, HasDerivAt F (slope (-j * I) x) x) :
    AddCircle.fourierCoeffOn (by positivity : 0 < 2 * π) corner j =
      (F 0 + F (2*π) - 2*F π) / (2*π) := by
  let z : ℂ := -j * I
  let g (x : ℝ) := cexp (z*x) * corner x
  have hg : Continuous g := by unfold g corner; fun_prop
  have hi (a b : ℝ) : (∫ x in a..b, slope z x) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      ((show Continuous (slope z) by unfold slope; fun_prop).intervalIntegrable _ _)
  have hl : (∫ x in 0..π, g x) = -(F π - F 0) := by
    rw [← hi, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    have h : x/π - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ Real.pi_pos).mpr (by simpa using hx.2))
    simp [g, corner, abs_of_nonpos h, slope]
    ring
  have hr : (∫ x in π..2*π, g x) = F (2*π) - F π := by
    rw [← hi]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : π ≤ 2*π)] at hx
    have h : 0 ≤ x/π - 1 := sub_nonneg.mpr ((le_div_iff₀ Real.pi_pos).mpr (by simpa using hx.1))
    simp [g, corner, abs_of_nonneg h, slope]
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  have e (x : ℝ) : AddCircle.fourier (-j) (x : AddCircle (2*π)) • corner x = g x := by
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    unfold g z
    congr 2
    push_cast
    field_simp [pi_ne]
  simp_rw [e]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 π)
    (hg.intervalIntegrable π (2*π)), hl, hr, Complex.real_smul]
  push_cast
  ring

private lemma zero : AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) corner 0 = 1/2 := by
  let F (x : ℝ) := (x : ℂ)^2/(2*π) - x
  have h (x : ℝ) : HasDerivAt F (slope (-(0:ℤ)*I) x) x := by
    have d : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
    convert ((d.pow 2).div_const (2*π:ℂ)).sub d using 1
    simp [slope]
    ring
  rw [split 0 F h]
  unfold F
  push_cast
  field_simp [pi_ne]
  ring

private lemma nonzero (j : ℤ) (hj : j ≠ 0) :
    AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) corner j =
      (1-cexp (-j*I*π)) / (π^2 * (j:ℂ)^2) := by
  let z : ℂ := -j * I
  have hz : z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hj)) I_ne_zero
  let F (x : ℝ) := cexp (z*x) * (z*((x:ℂ)/π-1) - 1/π) / z^2
  have h (x : ℝ) : HasDerivAt F (slope z x) x := by
    have d : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := ofRealCLM.hasDerivAt
    convert (((d.const_mul z).cexp).mul
      ((((d.div_const (π:ℂ)).sub_const 1).const_mul z).sub_const (1/π:ℂ))).div_const (z^2) using 1
    unfold slope
    field_simp [hz, pi_ne]
    ring
  have e : cexp (z * ↑(2*π:ℝ)) = 1 := by
    rw [show z * ↑(2*π:ℝ) = ((-j : ℤ):ℂ) * (2*π*I) by unfold z; push_cast; ring,
      exp_int_mul_two_pi_mul_I]
  rw [split j F h]
  unfold F
  rw [e, ofReal_zero, mul_zero, Complex.exp_zero,
    show z^2 = -(j:ℂ)^2 by rw [show z = -j*I from rfl, mul_pow, I_sq, neg_sq]; ring]
  change _ = (1-cexp (z*π)) / _
  push_cast
  have hc : (j:ℂ) ≠ 0 := by exact_mod_cast hj
  field_simp [pi_ne, hc]
  ring

theorem certificate (j : ℤ) :
    AddCircle.fourierCoeffOn (by positivity : 0 < 2*π) corner j =
      if j = 0 then 1/2 else if Odd j then 2 / (π^2 * (j:ℂ)^2) else 0 := by
  split_ifs with hj ho
  · subst j; exact zero
  · rw [nonzero j hj]
    obtain ⟨k, rfl⟩ := ho
    rw [show -((↑(2*k+1:ℤ)):ℂ)*I*π = ((-k:ℤ):ℂ)*(2*π*I) + -(π*I) by push_cast; ring,
      Complex.exp_add, exp_int_mul_two_pi_mul_I, Complex.exp_neg, exp_pi_mul_I]
    norm_num
  · rw [nonzero j hj]
    obtain ⟨k, rfl⟩ := (Int.even_or_odd j).resolve_right ho
    rw [show -((↑(k+k:ℤ)):ℂ)*I*π = ((-k:ℤ):ℂ)*(2*π*I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
    simp

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Fourier
