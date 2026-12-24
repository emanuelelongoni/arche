import Mathlib

open MeasureTheory Filter Real
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Transform.Integrable

open scoped Convolution
open ContinuousLinearMap FourierTransform

lemma decay {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) ∧ Tendsto (𝓕 f) (cocompact ℝ) (𝓝 0) := by
  let T := Real.Lp.fourierTransformCLM ℝ ℂ
  let v := (memLp_one_iff_integrable.mpr hf).toLp f
  have eq : ⇑(T v) = 𝓕 f := fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)
  rw [← eq]
  refine ⟨(T v).continuous, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp (T.continuous.continuousAt (x := v))
    (ε/2) (half_pos hε)
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp
    (SchwartzMap.denseRange_toLpCLM ENNReal.one_ne_top v) δ hd
  rw [dist_comm] at hg
  have near := h hg
  filter_upwards [Metric.tendsto_nhds.mp (𝓕 g).tendsto_cocompact (ε/2) (half_pos hε)] with x hx
  have p := (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt near
  have e : T (g.toLp 1 volume) x = 𝓕 g x := by
    rw [SchwartzMap.toLp, dite_eq_right one_ne_zero]
    exact congrFun (fourierTransform_toLp (g.memLp 1 one_ne_zero volume)) x
  change dist (T (g.toLp 1 volume) x) (T v x) < ε/2 at p
  rw [e, dist_comm] at p
  exact (dist_triangle _ (𝓕 g x) _).trans_lt ((add_lt_add p hx).trans_eq (add_halves ε))

lemma tests {f : ℝ → ℂ} (hf : Integrable f) (hz : 𝓕 f = 0)
    (g : 𝓢(ℝ, ℂ)) : (∫ x, f x * g x) = 0 := by
  let h := 𝓕⁻ g
  have hhat : 𝓕 h = g := fourier_fourierInv_eq g
  have swap : (∫ x, 𝓕 f x * h x) = ∫ x, f x * 𝓕 h x := by
    change (∫ x, 𝓕 f x • h x) = ∫ x, f x • 𝓕 ⇑h x
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf h.integrable)
  rw [hhat, hz] at swap
  simpa using swap.symm

lemma boundedTests {f u : ℝ → ℂ} (hf : Integrable f) (hz : 𝓕 f = 0)
    (hu : Integrable u) (hc : HasCompactSupport u) (hb : ∀ x, ‖u x‖ ≤ 1) :
    (∫ x, f x * u x) = 0 := by
  let r (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let φ (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨r n/2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  let g (n : ℕ) : 𝓢(ℝ, ℂ) :=
    ((φ n).hasCompactSupport_normed (μ := volume) |>.convolution (μ := volume) L hc).toSchwartzMap
      (((φ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left L
        (φ n).contDiff_normed hu.locallyIntegrable)
  have bound (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ 1 := by
    rw [← dist_zero_right]
    exact dist_convolution_le zero_le_one (φ n).support_normed_eq.subset
      (φ n).nonneg_normed (φ n).integral_normed hu.1 (fun t _ => by simpa using hb t)
  have conv : ∀ᵐ x, Tendsto (fun n => g n x) atTop (𝓝 (u x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ)
      (K := 2) _ _ hu.locallyIntegrable
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards with n
      change r n ≤ 2 * (r n / 2)
      linarith
  have lim : Tendsto (fun n => ∫ x, f x * g n x) atTop (𝓝 (∫ x, f x * u x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    · exact fun n => hf.1.mul (g n).continuous.aestronglyMeasurable
    · exact hf.norm
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bound n x)
    · filter_upwards [conv] with x hx using hx.const_mul _
  exact tendsto_nhds_unique lim (by simp_rw [tests hf hz]; exact tendsto_const_nhds)

set_option maxHeartbeats 600000 in
/-- ana.transform.integrable.proof. Uniform approximation and bounded smooth tests. -/
theorem integrableTransform {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) ∧ Tendsto (𝓕 f) (cocompact ℝ) (𝓝 0) ∧
    (𝓕 f = 0 → f =ᵐ[volume] 0) := by
  refine ⟨(decay hf).1, (decay hf).2, ?_⟩
  intro hz
  let s (x : ℝ) := conj (f x) / (‖f x‖ : ℂ)
  have hs : AEStronglyMeasurable s volume := by
    have h := hf.aestronglyMeasurable.aemeasurable
    unfold s
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  have bd (x : ℝ) : ‖s x‖ ≤ 1 := by
    simp only [s, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self_le_one _
  have localZero (n : ℕ) : ∀ᵐ x, ‖x‖ ≤ (n : ℝ) → f x = 0 := by
    let K := Metric.closedBall (0 : ℝ) n
    have m : MeasurableSet K := measurableSet_closedBall
    have i : Integrable (K.indicator s) :=
      (integrable_indicator_iff m).mpr ((integrableOn_const (C := (1 : ℝ))
        (isCompact_closedBall (0 : ℝ) n).measure_lt_top.ne).mono' hs.restrict
          (Eventually.of_forall bd))
    have c : HasCompactSupport (K.indicator s) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        Set.support_indicator_subset
    have z := boundedTests hf hz i c (fun x => by
      by_cases h : x ∈ K <;> simp [h, bd])
    have prod : (fun x => f x * K.indicator s x) =
        fun x => ((K.indicator (fun t => ‖f t‖) x : ℝ) : ℂ) := by
      funext x
      by_cases h : x ∈ K
      · simp only [Set.indicator_of_mem h, s, ← mul_div_assoc, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        by_cases e : f x = 0
        · simp [e]
        field_simp
      · simp [h]
    rw [prod, integral_complex_ofReal, Complex.ofReal_eq_zero] at z
    have ae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => norm_nonneg _) x)
      (hf.norm.indicator m)).mp z
    filter_upwards [ae] with x hx h
    have hK : x ∈ K := by simpa [K] using h
    simpa [hK] using hx
  filter_upwards [ae_all_iff.mpr localZero] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact hx n hn

end Arche.Lessons.Transform.Integrable
