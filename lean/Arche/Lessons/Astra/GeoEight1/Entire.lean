import Arche.Lessons.Astra.GeoEight1.Shared

set_option autoImplicit false
open scoped RealInnerProductSpace Topology ENNReal
open MeasureTheory Filter Set
noncomputable section

namespace Arche.Lessons.Astra.GeoEight1.Entire
open Shared

variable {n : ℕ}

/-- Integrating the exponential series term by term on the support of f. -/
private lemma series (A : E n → ℂ) (ha : Continuous A) (f : E n → ℂ)
    (hf : Continuous f) (hc : HasCompactSupport f) (z : ℂ) :
    HasSum (fun k : ℕ => (∫ x, A x ^ k / k.factorial * f x) * z ^ k)
      (∫ x, Complex.exp (A x * z) * f x) := by
  let T (k : ℕ) (x : E n) := (A x * z)^k / k.factorial * f x
  have bound (x : E n) : HasSum (fun k => ‖T k x‖) (Real.exp ‖A x * z‖ * ‖f x‖) := by
    simpa [T, norm_mul, norm_div, norm_pow, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp ‖A x * z‖).mul_right ‖f x‖
  have eq (k : ℕ) : (∫ x, A x ^ k / k.factorial * f x) * z ^ k = ∫ x, T k x := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [T]
    rw [mul_pow]
    ring
  simp_rw [eq]
  apply hasSum_integral_of_dominated_convergence (F := T) (fun k x => ‖T k x‖)
  · intro k
    exact (show Continuous (T k) by unfold T; fun_prop).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => le_rfl
  · exact Eventually.of_forall fun x => (bound x).summable
  · simp_rw [fun x => (bound x).tsum_eq]
    exact (show Continuous (fun x => Real.exp ‖A x * z‖ * ‖f x‖) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hc.norm)
  · refine Eventually.of_forall fun x => ?_
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (A x * z)).mul_right (f x)

private lemma entire (g : ℂ → ℂ) (c : ℕ → ℂ)
    (hs : ∀ z, HasSum (fun k => c k * z^k) (g z)) : AnalyticOnNhd ℂ g univ := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have rad : p.radius = ∞ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      (hs (r : ℝ)).summable.norm
  have h : HasFPowerSeriesOnBall g p 0 ∞ := by
    refine ⟨rad.ge, by simp, fun {z} _ => ?_⟩
    simpa only [zero_add, p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs z
  exact fun z _ => h.analyticAt_of_mem (edist_lt_top _ _)

theorem impossible [NeZero n] {f : E n → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
    (support : ∀ x, r ≤ ‖x‖ → f x = 0) (eigen : ∀ y, hat f y = (f y : ℂ)) : f 0 = 0 := by
  let e : E n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  let A (x : E n) := -(2 * Real.pi * Complex.I) * (⟪e,x⟫ : ℂ)
  let g (z : ℂ) := ∫ x, Complex.exp (A x * z) * (f x : ℂ)
  have hc : HasCompactSupport (fun x => (f x : ℂ)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E n) r)
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp [support x hx.le]
  have hg : AnalyticOnNhd ℂ g univ :=
    entire g _ (series A (by unfold A; fun_prop) _ (by fun_prop) hc)
  have axis (t : ℝ) : g t = (f (t • e) : ℂ) := by
    rw [← eigen]
    unfold g hat
    apply integral_congr_ae
    filter_upwards with x
    simp only [A, real_inner_smul_left, Complex.ofReal_mul]
    ring_nf
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] r) (𝓝[≠] (r : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => (ne_of_gt ht) (Complex.ofReal_injective h)
  have hz : g = fun _ => 0 := by
    apply hg.eq_of_frequently_eq analyticOnNhd_const (z₀ := (r : ℂ))
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hrt : r < t := ht
    rw [axis, support _ (by rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hr.trans hrt).le]; exact hrt.le)]
    simp
  simpa [hz] using (axis 0).symm

end Arche.Lessons.Astra.GeoEight1.Entire
