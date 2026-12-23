import Mathlib

open MeasureTheory FourierTransform Real Filter Set Topology
open scoped FourierTransform SchwartzMap NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Transform.Sinc
open scoped ContDiff Convolution

private lemma pair (g : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ x, (𝓕 g) x • f x) = ∫ x, g x • 𝓕 f x := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable hf)

private def test (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    𝓢(ℝ, ℂ) :=
  (hc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)

private lemma energy {f : ℝ → ℂ} (hf : Integrable f) (h2 : MemLp f 2) :
    (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  let u := h2.toLp f
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have he : ∀ᵐ x, (𝓕 u) x = 𝓕 f x := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (Lp.memLp (𝓕 u) |>.locallyIntegrable (by norm_num)) hc.locallyIntegrable
    intro g hg hcg
    let t := test g hg hcg
    have H := congrArg (fun D : 𝓢'(ℝ, ℂ) => D t) (Lp.fourier_toTemperedDistribution_eq u)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at H
    have H' : (∫ x, t x • (𝓕 u) x) = ∫ x, t x • 𝓕 f x := by
      rw [← H, ← pair t hf]
      exact integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [show u x = f x from hx])
    simpa [Complex.real_smul] using! H'
  have H := Lp.inner_fourier_eq u u
  rw [L2.inner_def, L2.inner_def] at H
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  refine Eq.trans ?_ (H.trans ?_)
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    simp
  · apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [show u x = f x from hx, inner_self_eq_norm_sq_to_K]
    simp

private def box : ℝ → ℂ := (Icc (-1/2 : ℝ) (1/2)).indicator fun _ => 1

private lemma boxNorm : (∫ x, ‖box x‖^2) = 1 := by
  have h : (fun x => ‖box x‖^2) =
      (Icc (-1/2 : ℝ) (1/2)).indicator (fun _ => (1 : ℝ)) := by
    ext x
    simp [box, indicator, apply_ite]
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc]
  norm_num

private lemma boxFT (x : ℝ) : 𝓕 box x = (sinc (π*x) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let c := -2 * ((π*x : ℝ) : ℂ) * Complex.I
  have h : (fun v : ℝ => Complex.exp (↑(-2 * π * v * x) * Complex.I) • box v) =
      (Icc (-1/2 : ℝ) (1/2)).indicator (fun v => Complex.exp (c*v)) := by
    funext v
    simp only [box, indicator, smul_eq_mul]
    split
    · rw [mul_one]
      unfold c
      push_cast
      ring_nf
    · simp
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)]
  by_cases hx : x = 0
  · subst x
    norm_num [c, intervalIntegral.integral_const]
  have hp := mul_ne_zero pi_ne_zero hx
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr hp)) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc, sinc_of_ne_zero hp, Complex.ofReal_div (sin _) _,
    Complex.ofReal_sin, Complex.sin, div_eq_iff hc]
  have hy := Complex.ofReal_ne_zero.mpr hp
  unfold c
  generalize (↑(π*x) : ℂ) = y at hy ⊢
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

private def tent (x : ℝ) : ℂ := ↑(max (1 - |x|) 0)

private lemma tentConv : convolution box box (ContinuousLinearMap.mul ℂ ℂ) volume = tent := by
  funext x
  let J := Icc (max (-1/2) (x-1/2)) (min (1/2) (x+1/2))
  have h : (fun y => box y * box (x-y)) = J.indicator (fun _ => (1 : ℂ)) := by
    funext y
    simp only [box, J, indicator, mem_Icc, max_le_iff, le_min_iff]
    split_ifs <;> simp <;> grind
  change (∫ y, box y * box (x-y)) = _
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const, volume_real_Icc,
    Complex.real_smul, mul_one]
  unfold tent
  congr 2
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx, min_eq_right (by linarith), max_eq_left (by linarith : x-1/2 ≤ -1/2)]
    ring_nf
  · rw [abs_of_nonneg hx, min_eq_left (by linarith), max_eq_right (by linarith : -1/2 ≤ x-1/2)]
    ring_nf

private lemma tentNorm : (∫ x, ‖tent x‖^2) = 2/3 := by
  let F := fun x : ℝ => (1 - |x|)^2
  have h : (fun x => ‖tent x‖^2) = (Icc (-1 : ℝ) 1).indicator F := by
    funext x
    simp only [tent, Complex.norm_real, norm_eq_abs, indicator, mem_Icc, ← abs_le]
    split
    · rw [max_eq_left (by linarith), sq_abs]
    · rw [max_eq_right (by linarith)]
      norm_num
  have hc : Continuous F := by unfold F; fun_prop
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1)]
  have he : (∫ x in (-1:ℝ)..0, F x) = ∫ x in (0:ℝ)..1, F x := by
    simpa [F] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1) F).symm
  have hi : (∫ x in (0:ℝ)..1, F x) = ∫ x in (0:ℝ)..1, (1-x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp [F, abs_of_nonneg hx.1]
  rw [he, hi, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2) 1, integral_pow]
  norm_num

/-- x.ana.transform.sinc.solution. Plancherel for the unit box and its convolution square. -/
theorem sincPowers :
    (∫ x : ℝ, sinc (π*x)^2) = 1 ∧ (∫ x : ℝ, sinc (π*x)^4) = 2/3 := by
  have hb (p : ℝ≥0∞) : MemLp box p := memLp_indicator_const p
    measurableSet_Icc.nullMeasurableSet _ (Or.inr (measure_Icc_lt_top.ne))
  have hi := memLp_one_iff_integrable.mp (hb 1)
  constructor
  · simpa [boxFT, sq_abs] using (energy hi (hb 2)).trans boxNorm
  · have hc : Continuous tent := by unfold tent; fun_prop
    have hs : HasCompactSupport tent := by
      apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (K := Icc (-1 : ℝ) 1)
      intro x hx
      rw [mem_Icc, ← abs_le]
      by_contra! h
      exact hx (by simp [tent, max_eq_right (by linarith : 1 - |x| ≤ 0)])
    have ht (x : ℝ) : 𝓕 tent x = (sinc (π*x) : ℂ)^2 := by
      rw [← tentConv, Real.fourier_mul_convolution_eq hi hi, boxFT, sq]
    have H := (energy (hc.integrable_of_hasCompactSupport hs)
      (hc.memLp_of_hasCompactSupport hs)).trans tentNorm
    simpa [ht, norm_pow, ← pow_mul, abs_pow] using H

end Arche.Lessons.Transform.Sinc
