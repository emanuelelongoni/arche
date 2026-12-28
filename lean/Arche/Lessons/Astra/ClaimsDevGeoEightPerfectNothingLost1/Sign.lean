import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Sign

open MeasureTheory Real Filter Set Topology Shared
open scoped FourierTransform NNReal ENNReal RealInnerProductSpace
noncomputable section

private def e : E 8 := EuclideanSpace.single 0 1
private lemma norm_e : ‖e‖ = 1 := by simp [e]

/- Adapt the exponential-series argument in Transform.BothBounded to the
restriction of the transform to the line spanned by e. -/
private def extensionF (f : E 8 → ℂ) (z : ℂ) :=
  ∫ x : E 8, Complex.exp (z * (⟪x,e⟫ : ℂ)) * f x

private def coeff (f : E 8 → ℂ) (n : ℕ) :=
  (∫ x : E 8, (⟪x,e⟫ : ℂ)^n * f x) / n.factorial

private lemma expansion {f : E 8 → ℂ} (hf : Integrable f) {R : ℝ}
    (hs : ∀ᵐ x, f x ≠ 0 → |⟪x,e⟫| ≤ R) (z : ℂ) :
    HasSum (fun n => coeff f n * z^n) (extensionF f z) := by
  let F := fun (n : ℕ) (x : E 8) => (z * (⟪x,e⟫ : ℂ))^n / (n.factorial : ℂ) * f x
  let B := fun (n : ℕ) (x : E 8) => (‖z‖ * R)^n / n.factorial * ‖f x‖
  have hb (x : E 8) : HasSum (fun n => B n x) (NormedSpace.exp (‖z‖ * R) * ‖f x‖) :=
    (NormedSpace.expSeries_div_hasSum_exp (‖z‖ * R)).mul_right _
  have h : HasSum (fun n => ∫ x, F n x) (extensionF f z) := by
    apply hasSum_integral_of_dominated_convergence (F := F) B
    · intro n
      exact (show Continuous (fun x : E 8 => (z * (⟪x,e⟫ : ℂ))^n / (n.factorial : ℂ)) by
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
        (NormedSpace.expSeries_div_hasSum_exp (z * (⟪x,e⟫ : ℂ))).mul_right (f x)
  convert h using 1
  funext n
  unfold coeff F
  rw [← integral_div, ← integral_mul_const]
  congr 1
  funext x
  rw [mul_pow]
  ring

private lemma entire {f : E 8 → ℂ} (hf : Integrable f) {R : ℝ}
    (hs : ∀ᵐ x, f x ≠ 0 → |⟪x,e⟫| ≤ R) :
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

private lemma restrictF (f : E 8 → ℂ) (x : ℝ) :
    extensionF f (phase x) = 𝓕 f (x • e) := by
  rw [Real.fourier_eq']
  unfold extensionF phase
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, real_inner_smul_right]
  push_cast
  ring_nf

private theorem vanishes {f : E 8 → ℂ} (hf : Integrable f) {R S : ℝ}
    (hs : ∀ᵐ x, f x ≠ 0 → |⟪x,e⟫| ≤ R)
    (ht : ∀ x : ℝ, S < |x| → 𝓕 f (x • e) = 0) : 𝓕 f 0 = 0 := by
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
  simpa using (restrictF f 0).symm.trans (hz (mem_univ _))

/-- The two sign restrictions would force compact support for both f
and its transform. The analytic restriction would then vanish at zero. -/
theorem not_self (f : E 8 → ℝ) (hc : Continuous f) (pos : 0 < f 0)
    (neg : ∀ x, Real.sqrt 2 ≤ ‖x‖ → f x ≤ 0)
    (npos : ∀ y, 0 ≤ (𝓕 (lift f) y).re) : 𝓕 (lift f) ≠ lift f := by
  intro eq
  rw [eq] at npos
  have outside (x : E 8) (hx : √2 ≤ ‖x‖) : lift f x = 0 := by
    have nonneg : 0 ≤ f x := npos x
    simp [lift, le_antisymm (neg x hx) nonneg]
  have support : HasCompactSupport (lift f) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E 8) (√2)) ?_
    intro x hx
    apply outside
    simpa [Metric.mem_closedBall] using (not_le.mp (show ¬ dist x 0 ≤ √2 from hx)).le
  have hcont : Continuous (lift f) := Complex.continuous_ofReal.comp hc
  have zero : 𝓕 (lift f) 0 = 0 := by
    apply vanishes (R := √2) (S := √2) (hcont.integrable_of_hasCompactSupport support)
    · apply Eventually.of_forall
      intro x hx
      have h : ‖x‖ < √2 := lt_of_not_ge (fun h => hx (outside x h))
      exact (abs_real_inner_le_norm x e).trans (by rw [norm_e, mul_one]; exact h.le)
    · intro t ht
      rw [eq]
      apply outside
      rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
      exact ht.le
  rw [eq] at zero
  exact pos.ne' (Complex.ofReal_eq_zero.mp zero)

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Sign
