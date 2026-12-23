import Mathlib

open MeasureTheory FourierTransform Real Filter Set Topology
open scoped FourierTransform SchwartzMap NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Transform.Sampling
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

open AddCircle
private abbrev a : ℝ := -1/2
private abbrev μ := @haarAddCircle 1 (by constructor; norm_num)
private abbrev H := Lp ℂ 2 μ
private def wave (x y : ℝ) := Complex.exp (↑(-2 * π * y * x) * Complex.I)
private lemma unitWave (x y : ℝ) : ‖wave x y‖ = 1 := by
  simp [wave, Complex.norm_exp]

private lemma period (x : ℝ) : MemLp (liftIoc 1 a (wave x)) 2 μ := by
  apply MemLp.haarAddCircle
  apply MemLp.memLp_liftIoc
  exact MemLp.of_bound (show Continuous (wave x) by unfold wave; fun_prop).aestronglyMeasurable
    1 (Eventually.of_forall fun y => (unitWave x y).le)

private def K (x : ℝ) : H := (period x).toLp _

private lemma unitK (x : ℝ) : ‖K x‖ = 1 := by
  have h : inner ℂ (K x) (K x) = 1 := by
    rw [L2.inner_def]
    trans ∫ _ : AddCircle 1, (1 : ℂ) ∂μ
    swap
    · simp [μ]
    apply integral_congr_ae
    filter_upwards [(period x).coeFn_toLp] with y hy
    rw [inner_self_eq_norm_sq_to_K, show K x y = _ from hy]
    simp [liftIoc, unitWave]
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖K x‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one, Complex.ofReal_pow] using! h
  nlinarith [norm_nonneg (K x)]

private lemma evalK (x : ℝ) (u : H) (g : ℝ → ℂ) (hu : u =ᵐ[μ] liftIoc 1 a g) :
    inner ℂ (K x) u = ∫ y in a..a+1, wave (-x) y * g y := by
  rw [L2.inner_def]
  trans ∫ y, inner ℂ (liftIoc 1 a (wave x) y) (liftIoc 1 a g y) ∂μ
  · apply integral_congr_ae
    filter_upwards [(period x).coeFn_toLp, hu] with y hy hz
    rw [show K x y = _ from hy, hz]
  rw [integral_haarAddCircle, inv_one, one_smul, ← AddCircle.intervalIntegral_preimage 1 a]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with y hy
  rw [uIoc_of_le (by linarith : a ≤ a+1)] at hy
  rw [liftIoc_coe_apply hy, liftIoc_coe_apply hy, RCLike.inner_apply, mul_comm]
  simp [wave, ← Complex.exp_conj, map_ofNat]

private lemma basisK (n : ℤ) : AddCircle.fourierLp (T := 1) 2 (-n) = K n := by
  apply Lp.ext
  refine (AddCircle.coeFn_fourierLp 2 (-n)).trans (EventuallyEq.trans ?_ (period n).coeFn_toLp.symm)
  filter_upwards with y
  have ht := (equivIoc (1:ℝ) a y).property
  rw [← coe_equivIoc (a := a) (y := y), AddCircle.fourier_coe_apply, liftIoc_coe_apply ht]
  unfold wave
  push_cast
  ring_nf

private lemma kernel (x : ℝ) (n : ℤ) :
    inner ℂ (K x) (K n) = (sinc (π*(x-n)) : ℂ) := by
  rw [evalK x (K n) (wave n) (period n).coeFn_toLp, ← sinc_neg, ← mul_neg, ← boxFT,
    Real.fourier_real_eq_integral_exp_smul]
  have h : (fun y : ℝ => wave (-(x-n)) y • box y) =
      (Icc a (a+1)).indicator (fun y => wave (-x) y * wave n y) := by
    funext y
    have e : a+1 = 1/2 := by norm_num [a]
    rw [e]
    simp only [box, a, indicator, smul_eq_mul]
    split
    · rw [mul_one]
      unfold wave
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    · simp
  change _ = ∫ y, wave (-(x-n)) y • box y
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]

/-- ana.transform.sampling.proof. Lift to the circle, use Parseval and
Plancherel, then integrate the Fourier sums against unit waves. -/
theorem sampling {g : ℝ → ℂ} (hg : MemLp g 2)
    (hs : ∀ᵐ y, y ∉ Icc (-1/2 : ℝ) (1/2) → g y = 0) :
    let f := fun x : ℝ => ∫ y in (-1/2 : ℝ)..1/2,
      Complex.exp (↑(2 * π * y * x) * Complex.I) * g y
    HasSum (fun n : ℤ => ‖f n‖^2) (∫ x, ‖f x‖^2) ∧
    HasSumUniformly (fun (n : ℤ) (x : ℝ) => f n * sinc (π*(x-n))) f := by
  intro f
  have e : a+1 = 1/2 := by norm_num [a]
  have hL : MemLp g 2 (volume.restrict (Ioc a (a+1))) := hg.restrict _
  have h := hL.memLp_liftIoc.haarAddCircle
  let u : H := h.toLp _
  have ev (x : ℝ) : inner ℂ (K x) u = f x := by
    rw [evalK x u g h.coeFn_toLp, e]
    simp [f, a, wave]
  have cf (n : ℤ) : AddCircle.fourierCoeff u (-n) = f n := by
    rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply,
      AddCircle.coe_fourierBasis, basisK, ev]
  have pa := (Equiv.neg ℤ).hasSum_iff.mpr (AddCircle.hasSum_sq_fourierCoeff u)
  have series := (Equiv.neg ℤ).hasSum_iff.mpr (AddCircle.hasSum_fourier_series_L2 u)
  simp only [Function.comp_def, Equiv.neg_apply, cf, basisK] at pa series
  constructor
  · let J := Icc (-1/2 : ℝ) (1/2)
    have hJ : J.indicator g =ᵐ[volume] g := by
      filter_upwards [hs] with y hy
      simp only [indicator]
      split
      · rfl
      · exact (hy ‹_›).symm
    have hi : Integrable g := by
      apply Integrable.congr _ hJ
      rw [integrable_indicator_iff measurableSet_Icc]
      exact (hg.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc
    have hf (x : ℝ) : f x = 𝓕 g (-x) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      unfold f
      rw [intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2),
        ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [hJ] with y hy
      simp only [J, indicator] at hy ⊢
      split
      · simp
      · rename_i hn
        rw [ite_eq_right hn] at hy
        simp [← hy]
    convert pa using 1
    simp_rw [hf]
    rw [integral_neg_eq_self (fun x => ‖𝓕 g x‖^2), energy hi hg]
    trans ∫ y, ‖liftIoc 1 a g y‖^2 ∂μ
    · rw [integral_haarAddCircle, inv_one, one_smul,
        ← AddCircle.intervalIntegral_preimage 1 a,
        intervalIntegral.integral_of_le (by linarith : a ≤ a+1)]
      trans ∫ y in Ioc a (a+1), ‖g y‖^2
      · rw [e, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        apply integral_congr_ae
        filter_upwards [hs] with y hy
        simp only [indicator, a]
        split <;> simp_all
      · exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by rw [liftIoc_coe_apply hy]
    · apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with y hy
      rw [show u y = _ from hy]
  · rw [hasSumUniformly_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp series ε hε] with s hS
    intro x
    rw [dist_comm, dist_eq_norm] at hS
    have hB := norm_inner_le_norm (𝕜 := ℂ) (K x) (u - ∑ n ∈ s, f n • K n)
    rw [unitK, one_mul, inner_sub_right, ev, inner_sum] at hB
    simp only [inner_smul_right, kernel] at hB
    simpa [dist_eq_norm] using hB.trans_lt hS

end Arche.Lessons.Transform.Sampling
