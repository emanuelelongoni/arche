import Mathlib

open MeasureTheory FourierTransform Real Filter Set Topology
open scoped FourierTransform SchwartzMap NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Transform.BothBounded
open scoped ContDiff

private lemma pair (g : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ x, (𝓕 g) x • f x) = ∫ x, g x • 𝓕 f x := by
  simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable hf)

private def test (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    𝓢(ℝ, ℂ) :=
  (hc.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)

private lemma unique {f : ℝ → ℂ} (hf : Integrable f) (hz : 𝓕 f = 0) :
    ∀ᵐ x, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hc
  have h := pair (𝓕⁻ (test g hg hc)) hf
  rw [fourier_fourierInv_eq, hz] at h
  simpa [test, Complex.real_smul] using! h

private def extensionF (f : ℝ → ℂ) (z : ℂ) :=
  ∫ x : ℝ, Complex.exp (z * x) * f x

private def coeff (f : ℝ → ℂ) (n : ℕ) :=
  (∫ x : ℝ, (x : ℂ)^n * f x) / n.factorial

private lemma expansion {f : ℝ → ℂ} (hf : Integrable f) {R : ℝ}
    (hs : ∀ᵐ x, f x ≠ 0 → |x| ≤ R) (z : ℂ) :
    HasSum (fun n => coeff f n * z^n) (extensionF f z) := by
  let F := fun (n : ℕ) (x : ℝ) => (z * x)^n / (n.factorial : ℂ) * f x
  let B := fun (n : ℕ) (x : ℝ) => (‖z‖ * R)^n / n.factorial * ‖f x‖
  have hb (x : ℝ) : HasSum (fun n => B n x) (NormedSpace.exp (‖z‖ * R) * ‖f x‖) :=
    (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * R)).mul_right _
  have h : HasSum (fun n => ∫ x, F n x) (extensionF f z) := by
    apply hasSum_integral_of_dominated_convergence (F := F) B
    · intro n
      exact (show Continuous (fun x : ℝ => (z * x)^n / (n.factorial : ℂ)) by
        fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · intro n
      filter_upwards [hs] with x hx
      by_cases h : f x = 0
      · simp [F, B, h]
      simp only [F, B, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      gcongr
      exact hx h
    · exact Eventually.of_forall fun x => (hb x).summable
    · simp_rw [(hb _).tsum_eq]
      exact hf.norm.const_mul _
    · filter_upwards with x
      simpa [Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z * (x : ℂ))).mul_right (f x)
  convert h using 1
  funext n
  unfold coeff F
  rw [← integral_div, ← integral_mul_const]
  congr 1
  funext x
  rw [mul_pow]
  ring

private lemma entire {f : ℝ → ℂ} (hf : Integrable f) {R : ℝ}
    (hs : ∀ᵐ x, f x ≠ 0 → |x| ≤ R) :
    AnalyticOnNhd ℂ (extensionF f) univ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (coeff f)
  have hp : HasFPowerSeriesOnBall (extensionF f) p 0 ⊤ := by
    refine ⟨?_, by simp, ?_⟩
    · apply le_of_eq
      symm
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      apply p.le_radius_of_summable
      simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
        (expansion hf hs (r : ℂ)).summable.norm
    · intro z _
      simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using expansion hf hs z
  exact fun z _ => hp.analyticAt_of_mem (by simp)

private def phase (x : ℝ) : ℂ := (-2 * (π : ℂ) * Complex.I) * x

private lemma restrictF (f : ℝ → ℂ) (x : ℝ) :
    extensionF f (phase x) = 𝓕 f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold extensionF phase
  congr 1
  funext y
  rw [smul_eq_mul]
  push_cast
  ring_nf

/-- x.ana.transform.both-bounded.solution. Expand the exponential, then use
the identity theorem on the imaginary axis and Fourier uniqueness. -/
theorem bothBounded {f : ℝ → ℂ} (hf : Integrable f) {R S : ℝ}
    (hs : ∀ᵐ x, f x ≠ 0 → |x| ≤ R) (ht : ∀ x, S < |x| → 𝓕 f x = 0) :
    ∀ᵐ x, f x = 0 := by
  have ha := entire hf hs
  have hz : EqOn (extensionF f) (fun _ => 0) univ := by
    apply ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_univ (mem_univ (phase S))
    have hlim : Tendsto phase (𝓝[>] S) (𝓝[≠] (phase S)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous phase by
        unfold phase; fun_prop).continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h : (-2 * (π : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))
          Complex.I_ne_zero
      exact fun he => (ne_of_gt (show S < x from hx))
        (Complex.ofReal_injective (mul_left_cancel₀ h he))
    refine Filter.Frequently.filter_mono ?_ hlim
    rw [frequently_map]
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (restrictF f x).trans (ht x (lt_of_lt_of_le hx (le_abs_self x)))
  apply unique hf
  funext x
  exact (restrictF f x).symm.trans (hz (mem_univ _))

end Arche.Lessons.Transform.BothBounded
