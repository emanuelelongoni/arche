import Arche.Lessons.Triangles.Centres
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The area of a triangle is the Lebesgue measure of its convex hull; it is half the absolute
value of the determinant. This is the fact that `geo.triangles.routh.proof` takes as known. -/

noncomputable section
namespace Arche.Lessons.Triangles.TriangleArea
open Complex MeasureTheory Set
open Arche.Lessons.Triangles.Centres (det)

/-- The area of the triangle with the vertices `a`, `b`, `c`, which may lie on one line. -/
def area (a b c : ℂ) : ℝ := (volume (convexHull ℝ {a, b, c})).toReal

/-- The triangle `0, 1, i`. -/
def unit : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

lemma volume_unit : volume unit = ENNReal.ofReal (1/2) := by
  let T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have mT : MeasurableSet T := by
    apply IsClosed.measurableSet
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have e : unit = Complex.measurableEquivRealProd ⁻¹' T := by
    ext z; simp [unit, T, Complex.measurableEquivRealProd_apply]
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage mT.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply mT]
  have sec (x : ℝ) : volume (Prod.mk x ⁻¹' T) =
      (Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    by_cases h : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem h]
      have : Prod.mk x ⁻¹' T = Icc 0 (1 - x) := by
        ext y; simp only [T, mem_preimage, mem_ofPred_eq, mem_Icc]
        exact ⟨fun k => ⟨k.2.1, by linarith [k.2.2]⟩, fun k => ⟨h.1, k.1, by linarith [k.2]⟩⟩
      rw [this, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem h]
      have : Prod.mk x ⁻¹' T = ∅ := by
        ext y; simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun k => h ⟨k.1, by linarith [k.2.1, k.2.2]⟩
      rw [this, measure_empty]
  simp_rw [sec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr hx.2

/-- The linear map that sends `1` to `u` and `i` to `v`. -/
def lin (u v : ℂ) : ℂ →ₗ[ℝ] ℂ := reLm.smulRight u + imLm.smulRight v

lemma det_lin (u v : ℂ) : LinearMap.det (lin u v) = u.re * v.im - u.im * v.re := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lin]
  ring

lemma hull (a b c : ℂ) :
    convexHull ℝ {a, b, c} = (fun z => a + z) '' (lin (b - a) (c - a) '' unit) := by
  rw [convexHull_insert (by simp), convexHull_pair, image_image]
  ext z
  simp only [convexJoin_singleton_left, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨y, ⟨p, q, hp, hq, hpq, rfl⟩, ⟨r, s, hr, hs, hrs, rfl⟩⟩
    refine ⟨⟨s * p, s * q⟩, ⟨mul_nonneg hs hp, mul_nonneg hs hq, ?_⟩, ?_⟩
    · change s * p + s * q ≤ 1
      rw [← mul_add, hpq]; linarith
    · obtain rfl : r = 1 - s := by linarith
      obtain rfl : p = 1 - q := by linarith
      simp [lin]; ring
  · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
    rcases (add_nonneg h1 h2).eq_or_lt with h | h
    · have r0 : w.re = 0 := by linarith
      have i0 : w.im = 0 := by linarith
      exact ⟨b, left_mem_segment _ _ _, by simpa [lin, r0, i0] using left_mem_segment ℝ a b⟩
    · refine ⟨_, ⟨w.re / (w.re + w.im), w.im / (w.re + w.im), by positivity, by positivity,
        by rw [← add_div, div_self h.ne'], rfl⟩,
        ⟨1 - (w.re + w.im), w.re + w.im, by linarith, h.le, by ring, ?_⟩⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
      simp [lin]; ring

/-- Twice the area is the absolute value of the determinant. -/
theorem area_eq (a b c : ℂ) : area a b c = |det a b c| / 2 := by
  rw [area, hull, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    det_lin, volume_unit, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by norm_num), det]
  ring

end Arche.Lessons.Triangles.TriangleArea
