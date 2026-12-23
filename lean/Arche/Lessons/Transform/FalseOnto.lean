import Mathlib

open MeasureTheory FourierTransform Real Filter Set Topology
open scoped FourierTransform SchwartzMap NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Transform.FalseOnto

private lemma tail {s : ℝ} (hs : 1 ≤ s) : |∫ t in (1:ℝ)..s, sinc t| ≤ 3 := by
  have hp (t : ℝ) (ht : t ∈ uIcc 1 s) : 0 < t := by
    rw [uIcc_of_le hs] at ht
    exact zero_lt_one.trans_le ht.1
  have hd (t : ℝ) (ht : t ∈ uIcc 1 s) :
      HasDerivAt (fun t : ℝ => t⁻¹) (-(t^2)⁻¹) t := by
    simpa [inv_pow] using (hasDerivAt_inv (hp t ht).ne')
  have hc : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (uIcc 1 s) :=
    (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hi := hc.intervalIntegrable (μ := volume)
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (v := fun t => -cos t) (v' := sin) (fun t _ => by simpa using! (hasDerivAt_cos t).neg)
    hi.neg (continuous_sin.intervalIntegrable _ _)
  have he' : (∫ t in (1:ℝ)..s, sinc t) = ∫ t in (1:ℝ)..s, t⁻¹ * sin t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [sinc_of_ne_zero (hp t ht).ne', div_eq_inv_mul]
  have hb : |∫ t in (1:ℝ)..s, -(t^2)⁻¹ * -cos t| ≤ 1 - s⁻¹ := by
    apply (intervalIntegral.abs_integral_le_integral_abs hs).trans
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.neg
    rw [intervalIntegral.integral_neg, inv_one] at H
    rw [show 1 - s⁻¹ = ∫ t in (1:ℝ)..s, (t^2)⁻¹ by linarith]
    apply intervalIntegral.integral_mono_on hs
      ((hc.neg.mul continuous_cos.neg.continuousOn).abs.intervalIntegrable) hi
    intro t _
    simp only [Pi.mul_apply, Pi.neg_apply]
    rw [abs_mul, abs_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  rw [he', he, inv_one, one_mul]
  have hu : |s⁻¹ * -cos s| ≤ s⁻¹ := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ s⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hb).trans (by
    rw [abs_neg]; linarith [abs_cos_le_one 1]))

private lemma primitive (s : ℝ) : |∫ t in (0:ℝ)..s, sinc t| ≤ 4 := by
  have h (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : |∫ t in (0:ℝ)..r, sinc t| ≤ 1 := by
    simpa [abs_of_nonneg hr] using (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := r) (f := sinc) (C := 1) (fun t _ => abs_sinc_le_one t)).trans
        (by simpa [abs_of_nonneg hr] using hr' : 1 * |r-0| ≤ 1)
  have H (r : ℝ) (hr : 0 ≤ r) : |∫ t in (0:ℝ)..r, sinc t| ≤ 4 := by
    rcases le_total r 1 with hh|hh
    · exact (h r hr hh).trans (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc.intervalIntegrable 0 1) (continuous_sinc.intervalIntegrable 1 r)]
    exact (abs_add_le _ _).trans (by linarith [h 1 zero_le_one le_rfl, tail hh])
  rcases le_total 0 s with hs|hs
  · exact H s hs
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := s) sinc
  simp only [sinc_neg, neg_zero] at he
  rw [he, intervalIntegral.integral_symm, abs_neg]
  exact H _ (neg_nonneg.mpr hs)

private lemma oscillation (c b : ℝ) (hb : exp 1 ≤ b) :
    |∫ t in exp 1..b, sin (c*t) / t| ≤ 8 := by
  have he : (∫ t in exp 1..b, sin (c*t) / t) = c • ∫ t in exp 1..b, sinc (c*t) := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    have ht' := (exp_pos 1).trans_le ht.1
    by_cases hc : c = 0
    · simp [hc]
    dsimp only
    rw [sinc_of_ne_zero (mul_ne_zero hc ht'.ne'), smul_eq_mul]
    field_simp
  rw [he, intervalIntegral.smul_integral_comp_mul_left,
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc.intervalIntegrable _ 0) (continuous_sinc.intervalIntegrable 0 _),
    intervalIntegral.integral_symm 0 (c*exp 1)]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [primitive (c*b), primitive (c*exp 1)])

private def w (t x : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * t) * Complex.I)
private def s (t x : ℝ) : ℂ := ↑(sin (2 * π * x * t))

private lemma oddPart {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ)
    (ho : 𝓕 f (-t) = -𝓕 f t) :
    𝓕 f t = -Complex.I * ∫ x, s t x * f x := by
  have hi (r : ℝ) : Integrable (fun x => w r x * f x) :=
    hf.bdd_mul (show Continuous (w r) by unfold w; fun_prop).aestronglyMeasurable
      (c := 1) (by filter_upwards with x; simp [w, Complex.norm_exp])
  calc
    _ = (𝓕 f t - 𝓕 f (-t)) / 2 := by rw [ho]; ring
    _ = _ := by
      simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      unfold w at hi
      rw [← integral_sub (hi t) (hi (-t)), ← integral_div, ← integral_const_mul]
      congr 1
      funext x
      simp only [s, Complex.ofReal_sin, Complex.sin]
      push_cast
      ring_nf
      simp [Complex.I_sq]
      ring

private lemma estimate {f : ℝ → ℂ} (hf : Integrable f) (ho : ∀ t, 𝓕 f (-t) = -𝓕 f t)
    {b : ℝ} (hb : exp 1 ≤ b) :
    ‖∫ t in exp 1..b, 𝓕 f t / (t : ℂ)‖ ≤ (∫ x, ‖f x‖) * 8 := by
  let J := Ioc (exp 1) b
  let A := fun (t x : ℝ) => (t : ℂ)⁻¹ * f x * s t x
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ)⁻¹) J := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact Complex.continuous_ofReal.continuousOn.inv₀
      (fun t ht => Complex.ofReal_ne_zero.mpr ((exp_pos 1).trans_le ht.1).ne')
  have hA : Integrable (Function.uncurry A) ((volume.restrict J).prod volume) := by
    apply (hi.mul_prod hf).mul_bdd (c := 1)
      (show Continuous (fun p : ℝ × ℝ => s p.1 p.2) by unfold s; fun_prop).aestronglyMeasurable
    filter_upwards with p
    simpa only [s, Complex.norm_real, norm_eq_abs] using abs_sin_le_one (2 * π * p.2 * p.1)
  have he (t : ℝ) : 𝓕 f t / (t : ℂ) = -Complex.I * ∫ x, A t x := by
    rw [oddPart hf t (ho t), div_eq_inv_mul, ← mul_assoc, mul_comm _ (-Complex.I),
      mul_assoc, ← integral_const_mul]
    congr 2
    funext x
    unfold A
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_of_le hb, integral_const_mul, integral_integral_swap hA,
    norm_mul, norm_neg, Complex.norm_I, one_mul, ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hA.integral_prod_right.norm (hf.norm.mul_const _)
  intro x
  have hx : (∫ t in J, A t x) =
      (↑(∫ t in exp 1..b, sin (2*π*x*t) / t) : ℂ) * f x := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hb,
      ← integral_mul_const]
    congr 1
    funext t
    unfold A s
    rw [Complex.ofReal_div]
    ring
  simp only [Function.uncurry_apply_pair]
  rw [hx, norm_mul, Complex.norm_real, norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (oscillation _ _ hb) (norm_nonneg _)

private def slow (t : ℝ) : ℂ :=
  ↑(t / max (exp 1) |t| / log (max (exp 1) |t|))

private lemma pos (t : ℝ) : 1 < max (exp 1) |t| :=
  lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) (le_max_left _ _)

private lemma value {t : ℝ} (ht : exp 1 ≤ t) : slow t = ↑(1 / log t) := by
  have ht' := (exp_pos 1).trans_le ht
  simp [slow, abs_of_pos ht', max_eq_right ht, ht'.ne']

private lemma decay : Tendsto slow (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun t : ℝ => |t|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  apply (tendsto_log_atTop.comp h).inv_tendsto_atTop.congr'
  filter_upwards [h.eventually (eventually_ge_atTop (exp 1))] with t ht
  have ht' := (exp_pos 1).trans_le ht
  have hl := log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans_le ht)
  rw [log_abs] at hl
  simp [slow, max_eq_right ht, abs_of_pos hl, ht'.ne']

private lemma grows {b : ℝ} (hb : exp 1 ≤ b) :
    (∫ t in exp 1..b, slow t / (t : ℂ)) = ↑(log (log b)) := by
  have ht (t : ℝ) (h : t ∈ uIcc (exp 1) b) : 1 < t := by
    rw [uIcc_of_le hb] at h
    exact (one_lt_exp_iff.mpr zero_lt_one).trans_le h.1
  have hd (t : ℝ) (h : t ∈ uIcc (exp 1) b) :
      HasDerivAt (fun t => log (log t)) (1 / log t / t) t := by
    have hp := ht t h
    convert (hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos hp).ne' using 1
    ring
  have hi : ContinuousOn (fun t => 1 / log t / t) (uIcc (exp 1) b) := by
    have hn : ∀ t ∈ uIcc (exp 1) b, t ≠ 0 := fun t h => (zero_lt_one.trans (ht t h)).ne'
    exact (continuousOn_const.div (continuousOn_id.log hn)
      (fun t h => (log_pos (ht t h)).ne')).div continuousOn_id hn
  trans ∫ t in exp 1..b, (↑(1 / log t / t) : ℂ)
  · apply intervalIntegral.integral_congr
    intro t h
    rw [uIcc_of_le hb] at h
    simp only [value h.1, Complex.ofReal_div]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    hi.intervalIntegrable, log_exp, log_one, sub_zero]

/-- ana.transform.false-onto.witness. The odd extension with linear middle
segment is in C₀ but cannot be the Fourier transform of an L¹ function. -/
theorem falseOnto : ∃ g : ℝ → ℂ, Continuous g ∧ Tendsto g (cocompact ℝ) (𝓝 0) ∧
    (∀ t, g (-t) = -g t) ∧ (∀ t, exp 1 ≤ t → g t = ↑(1 / log t)) ∧
    ¬ ∃ f : ℝ → ℂ, Integrable f ∧ 𝓕 f = g := by
  have ho (t : ℝ) : slow (-t) = -slow t := by simp [slow, neg_div]
  refine ⟨slow, ?_, decay, ho, fun _ => value, ?_⟩
  · have hn (t : ℝ) : max (exp 1) |t| ≠ 0 := (zero_lt_one.trans (pos t)).ne'
    exact Complex.continuous_ofReal.comp ((continuous_id.div (by fun_prop) hn).div
      (Continuous.log (by fun_prop) hn) fun t => (log_pos (pos t)).ne')
  rintro ⟨f, hf, he⟩
  let M := (∫ x, ‖f x‖) * 8
  obtain ⟨b, hb, hM⟩ := ((eventually_ge_atTop (exp 1)).and
    ((tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_gt_atTop M))).exists
  have H := estimate hf (by rw [he]; exact ho) hb
  rw [he, grows hb, Complex.norm_real, norm_eq_abs] at H
  exact (not_lt.mpr ((le_abs_self _).trans H)) hM


/-- ana.transform.false-onto.witness, density assertion. Cut off and approximate
by a smooth compactly supported function, then invert in Schwartz space. -/
theorem density {g : ℝ → ℂ} (hg : Continuous g) (ht : Tendsto g (cocompact ℝ) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℂ, Integrable f ∧ ∀ x, dist (𝓕 f x) (g x) < ε := by
  obtain ⟨K, hK, hs⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : ℝ) := ⟨|r|+1, |r|+2, by positivity, by linarith⟩
  have hb : ∀ x, dist ((⇑b • g) x) (g x) < ε/2 := by
    intro x
    by_cases hx : x ∈ K
    · have h : x ∈ Metric.closedBall 0 b.rIn :=
        Metric.closedBall_subset_closedBall (by dsimp [b]; linarith [le_abs_self r]) (hr hx)
      simp [b.one_of_mem_closedBall h, he]
    · have h : dist (g x) 0 < ε/2 := hs hx
      rw [dist_zero_right] at h
      change dist (b x • g x) (g x) < ε/2
      rw [dist_eq_norm, show b x • g x - g x = (b x - 1) • g x by rw [sub_smul, one_smul], norm_smul, norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr b.le_one)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by
        linarith [show 0 ≤ b x from b.nonneg])) h
  obtain ⟨u, hu, hd, hu'⟩ := Continuous.exists_contDiff_approx ⊤
    (b.continuous.smul hg) (continuous_const (y := ε/2)) (fun _ => by positivity)
  have hc : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (tsupport (⇑b • g)) from b.hasCompactSupport.smul_right)
      (hu'.trans (subset_tsupport _))
  let v : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hu
  refine ⟨⇑(𝓕⁻ v : 𝓢(ℝ, ℂ)), (𝓕⁻ v).integrable, fun x => ?_⟩
  rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  change dist (u x) (g x) < ε
  exact (dist_triangle _ ((⇑b • g) x) _).trans_lt (by
    have H : dist (u x) ((⇑b • g) x) < ε/2 := hd x
    linarith [hb x])

set_option maxHeartbeats 450000 in
/-- ana.transform.false-onto.witness, sufficient condition. Two derivatives
give an integrable majorant for the transform, so inversion applies. -/
theorem twiceDiff {g : ℝ → ℂ} (hc : ContDiff ℝ 2 g) (hg : Integrable g)
    (h1 : Integrable (deriv g)) (h2 : Integrable (deriv (deriv g))) :
    ∃ f : ℝ → ℂ, Integrable f ∧ 𝓕 f = g := by
  have hd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) g by convert hc using 1; norm_num)).2.2
  have h := Real.fourier_deriv h1 (hd.differentiable (by norm_num)) h2
  rw [Real.fourier_deriv hg (hc.differentiable (by norm_num)) h1] at h
  have hF : Integrable (𝓕 g) := by
    have ha : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
    apply (integrable_inv_one_add_sq.const_mul
      ((∫ t, ‖g t‖) + ∫ t, ‖deriv (deriv g) t‖)).mono' ha.aestronglyMeasurable
    filter_upwards with x
    have H := Real.norm_fourier_le_integral_norm (deriv (deriv g)) x
    rw [h] at H
    simp only [norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_eq_abs, abs_of_pos pi_pos,
      Complex.norm_I, mul_one] at H
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one]
    refine add_le_add (Real.norm_fourier_le_integral_norm g x) (le_trans ?_ H)
    rw [← sq_abs x]
    have hp : 1 ≤ 2*π := by linarith [pi_gt_three]
    calc
      _ = 1 * |x| * (1 * |x| * ‖𝓕 g x‖) := by ring
      _ ≤ _ := by gcongr
  refine ⟨𝓕⁻ g, ?_, hc.continuous.fourier_fourierInv_eq hg hF⟩
  rw [show 𝓕⁻ g = fun x => 𝓕 g (-x) from funext (Real.fourierInv_eq_fourier_neg g)]
  exact hF.comp_neg


end Arche.Lessons.Transform.FalseOnto
