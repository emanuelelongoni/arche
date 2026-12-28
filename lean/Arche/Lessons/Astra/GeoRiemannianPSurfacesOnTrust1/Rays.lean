import Mathlib

/-! Stretching the rays of a star-shaped open set. We use the integral
directly as the new ray parameter. Before a finite exit the logarithm
of the positive weight drops arbitrarily far, and its derivative is
bounded in absolute value by a constant times the stretch integrand. -/

namespace Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Rays

open scoped ContDiff
open Set intervalIntegral MeasureTheory

private lemma integrable {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : 0 ≤ b)
    (pos : ∀ t ∈ Icc 0 b, 0 < f t) : IntervalIntegrable (fun t => (f t)⁻¹) volume 0 b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hb]
  exact hf.continuousOn.inv₀ (fun t ht => (pos t ht).ne')

/-- If the weight has dropped by the factor exp(-K) and K bounds the
derivative, the ray has already stretched far enough. -/
private lemma log_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {b K : ℝ} (hb : 0 ≤ b) (hk : 0 < K) (pos : ∀ t ∈ Icc 0 b, 0 < f t)
    (bound : ∀ t ∈ Icc 0 b, -deriv f t ≤ K) (drop : f b = f 0 * Real.exp (-K)) :
    1 ≤ ∫ t in (0:ℝ)..b, (f t)⁻¹ := by
  have hd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hi : IntervalIntegrable (fun t => -(deriv f t / f t)) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact (hd.continuousOn.div hf.continuous.continuousOn
      (fun t ht => (pos t ht).ne')).neg
  have e : (∫ t in (0:ℝ)..b, -(deriv f t / f t)) = -Real.log (f b) - -Real.log (f 0) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun t => -Real.log (f t)) ?_ hi
    rw [uIcc_of_le hb]
    intro t ht
    exact (((hf.differentiable (by simp) t).hasDerivAt).log (pos t ht).ne').neg
  have le := integral_mono_on hb hi ((integrable hf.continuous hb pos).const_mul K)
    (fun t ht => by
      rw [div_eq_mul_inv, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (bound t ht) (inv_pos.mpr (pos t ht)).le)
  rw [e, drop, Real.log_mul (pos 0 (left_mem_Icc.mpr hb)).ne' (Real.exp_pos _).ne',
    Real.log_exp, intervalIntegral.integral_const_mul] at le
  apply le_of_mul_le_mul_left _ hk
  linarith

private lemma reach {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : 0 < f 0)
    (h1 : ∀ t, f t ≤ 1)
    (seg : ∀ b : ℝ, 0 < f b → ∀ t ∈ Icc 0 b, 0 < f t) :
    ∃ s : ℝ, 0 < f s ∧ (∫ t in (0:ℝ)..s, (f t)⁻¹) = 1 := by
  have far : ∃ b : ℝ, 0 ≤ b ∧ 0 < f b ∧ 1 ≤ ∫ t in (0:ℝ)..b, (f t)⁻¹ := by
    by_cases h : 0 < f 1
    · refine ⟨1, zero_le_one, h, ?_⟩
      have hpos := seg 1 h
      have le := integral_mono_on zero_le_one (intervalIntegrable_const (c := (1:ℝ)))
        (integrable hf.continuous zero_le_one hpos)
        (fun t ht => (one_le_inv₀ (hpos t ht)).mpr (h1 t))
      simpa using le
    · have hd := hf.continuous_deriv (by simp)
      obtain ⟨C, hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
        hd.continuousOn
      let K := |C| + 1
      have hk : 0 < K := by unfold K; positivity
      have pos := mul_pos h0 (Real.exp_pos (-K))
      have lt := mul_lt_of_lt_one_right h0 (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hk))
      obtain ⟨b, hb, drop⟩ := intermediate_value_Icc' zero_le_one hf.continuous.continuousOn
        (show f 0 * Real.exp (-K) ∈ Icc (f 1) (f 0) from ⟨(not_lt.mp h).trans pos.le, lt.le⟩)
      have pb : 0 < f b := drop.symm ▸ pos
      refine ⟨b, hb.1, pb, log_bound hf hb.1 hk (seg b pb) ?_ drop⟩
      intro t ht
      have e := hc t ⟨ht.1, ht.2.trans hb.2⟩
      rw [Real.norm_eq_abs] at e
      unfold K
      linarith [neg_le_abs (deriv f t), le_abs_self C]
  obtain ⟨b, hb, pb, le⟩ := far
  have hcont := continuousOn_primitive_interval' (integrable hf.continuous hb (seg b pb))
    (a := (0:ℝ)) left_mem_uIcc
  rw [uIcc_of_le hb] at hcont
  obtain ⟨s, hs, eq⟩ := intermediate_value_Icc hb hcont (show (1:ℝ) ∈
    Icc (∫ t in (0:ℝ)..0, (f t)⁻¹) (∫ t in (0:ℝ)..b, (f t)⁻¹) from ⟨by simp, le⟩)
  exact ⟨s, seg b pb s hs, eq⟩

/-- Surjectivity of the direct integral stretch in the star-shaped lemma. -/
theorem surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (_ho : IsOpen U) (hz : (0:E) ∈ U)
    (hs : StarConvex ℝ 0 U) (φ : E → ℝ) (hp : ContDiff ℝ ∞ φ)
    (he : ∀ x, 0 < φ x ↔ x ∈ U) (hb : ∀ x, φ x ≤ 1) :
    Set.SurjOn (fun x => (∫ t in (0:ℝ)..1, (φ (t • x))⁻¹) • x) U Set.univ := by
  intro y _
  let f := fun t : ℝ => φ (t • y)
  have hf : ContDiff ℝ ∞ f := hp.comp (contDiff_id.smul contDiff_const)
  have h0 : 0 < f 0 := by simpa [f] using (he 0).mpr hz
  have seg (b : ℝ) (pb : 0 < f b) (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < f t := by
    rcases eq_or_lt_of_le (ht.1.trans ht.2) with e | e
    · rwa [show t = 0 by linarith [ht.1, ht.2]]
    have h := hs.smul_mem ((he _).mp pb) (div_nonneg ht.1 e.le)
      ((div_le_one e).mpr ht.2)
    rw [smul_smul, div_mul_cancel₀ _ e.ne'] at h
    exact (he _).mpr h
  obtain ⟨s, ps, eq⟩ := reach hf h0 (fun t => hb _) seg
  refine ⟨s • y, (he _).mp ps, ?_⟩
  have e := smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) (fun t => (f t)⁻¹) s
  rw [zero_mul, one_mul, eq, smul_eq_mul, mul_comm] at e
  simp only [smul_smul]
  rw [show (∫ t in (0:ℝ)..1, (φ ((t * s) • y))⁻¹) * s = 1 from e, one_smul]

end Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Rays
