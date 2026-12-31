import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared

/-! Read heights using the surface-area measure and recover a continuous value from small caps. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Surface

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Arche.Lessons.Approximation.Legendre
open Arche.Lessons.Astra.AnaSphereBallAndSquare2


lemma finite {f : S → ℂ} (h : Continuous f) : Integrable f σ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma cap_eq (a : S) (c : ℝ) : cap a c = height a ⁻¹' Icc c 1 := by
  ext x
  exact ⟨fun h => ⟨h, (height_mem a x).2⟩, fun h => h.1⟩

lemma area (a : S) {c : ℝ} (hc : -1 ≤ c) (hd : c ≤ 1) :
    σ.real (cap a c) = 2 * Real.pi * (1 - c) := by
  rw [measureReal_def, cap_eq]
  have h : σ (height a ⁻¹' Icc c 1) = ENNReal.ofReal (2 * Real.pi * (1 - c)) :=
    Slices.certificate.2.2.1 a c 1 hc hd le_rfl
  rw [h, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hd))]

lemma area_pos (a : S) {c : ℝ} (hc : -1 ≤ c) (hd : c < 1) : 0 < σ.real (cap a c) := by
  rw [area a hc hd.le]
  exact mul_pos (by positivity) (sub_pos.mpr hd)

lemma slice (a : S) {c : ℝ} (hc : -1 ≤ c) (hd : c ≤ 1) (u : ℝ → ℝ) (hu : Continuous u) :
    (∫ x in cap a c, u (height a x) ∂σ) = 2 * Real.pi * ∫ t in c..1, u t := by
  have hm : σ.map (height a) = ENNReal.ofReal (2 * Real.pi) • volume.restrict (Icc (-1 : ℝ) 1) :=
    Slices.height_measure a
  rw [cap_eq, ← setIntegral_map measurableSet_Icc hu.aestronglyMeasurable
      (height_cont a).measurable.aemeasurable, hm, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc hc le_rfl),
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hd]

lemma zonal_int (l : ℕ) (a : S) {c : ℝ} (hc : -1 ≤ c) (hd : c ≤ 1) :
    (∫ x in cap a c, zonal l a x ∂σ) = ((2 * Real.pi * G l c : ℝ) : ℂ) := by
  unfold zonal
  rw [integral_complex_ofReal, slice a hc hd _ (P l).continuous]
  rfl

lemma self (a : S) : height a a = 1 := by
  simp [height]

lemma recover {f : S → ℂ} (hf : Continuous f) (a : S)
    (hz : ∀ c : ℝ, -1 < c → c < 1 → (∫ x in cap a c, f x ∂σ) = 0) : f a = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := a)) _ (half_pos hp)
  let c := max 0 (1-r^2/4)
  have hc : -1 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hd : c < 1 := max_lt zero_lt_one (by nlinarith [sq_pos_of_pos hr])
  have he (x : S) (hx : x ∈ cap a c) : ‖f a - f x‖ ≤ ‖f a‖ / 2 := by
    have hi := (le_max_right (0:ℝ) (1-r^2/4)).trans (show c ≤ height a x from hx)
    have hl : dist x a < r := by
      have hh : dist x a ^ 2 = 2 - 2 * height a x := by
        rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub, norm_sub_sq_real]
        simp [height]
        ring
      nlinarith
    rw [← dist_eq_norm, dist_comm]
    exact (h hl).le
  have ht := norm_setIntegral_le_of_norm_le_const (measure_lt_top σ (cap a c)) he
  rw [integral_sub (integrable_const _) (finite hf).restrict, hz c hc hd, sub_zero, setIntegral_const,
    norm_smul, Real.norm_of_nonneg (area_pos a hc.le hd).le, mul_comm] at ht
  exact (not_le_of_gt (half_lt_self hp)) (le_of_mul_le_mul_right ht (area_pos a hc.le hd))

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Surface
