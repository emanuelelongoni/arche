import Arche.Lessons.Astra.GeoCurvesCurves1.Angular

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Disc
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves
open Arche.Lessons.Astra.GeoCurvesCurves1.Angular
variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

variable {R : ℝ}

/-- Radial integration of the absolute kernel, including its singular centre. -/
lemma radial (hR : 0 < R) :
    let H := fun u : ℂ => (Iio (2*R)).indicator (fun r : ℝ => r⁻¹) ‖u‖
    Integrable H ∧ (∫ u, H u) = 4 * π * R := by
  let f := (Iio (2*R)).indicator (fun r : ℝ => r⁻¹)
  have e : EqOn (fun r => r ^ (Module.finrank ℝ ℂ - 1) • f r)
      ((Iio (2*R)).indicator fun _ => (1:ℝ)) (Ioi 0) := by
    intro r hr
    have ne := (mem_Ioi.mp hr).ne'
    by_cases h : r ∈ Iio (2*R)
    · simp [f, indicator_of_mem h, ne]
    · simp [f, indicator_of_notMem h]
  change Integrable (fun u : ℂ => f ‖u‖) ∧ (∫ u : ℂ, f ‖u‖) = _
  constructor
  · rw [integrable_fun_norm_addHaar _ (f := f), integrableOn_congr_fun e measurableSet_Ioi,
      IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    exact integrableOn_const (measure_Ioo_lt_top.ne)
  · rw [integral_fun_norm_addHaar _ f, setIntegral_congr_fun measurableSet_Ioi e,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
      Real.volume_real_Ioo, sub_zero, max_eq_left (by positivity), finrank_real_complex]
    simp [Measure.real, Complex.volume_ball]
    ring

lemma bound (hz : ‖z‖ < R) :
    IntegrableOn (fun w : ℂ => (z - w)⁻¹) (ball 0 R) ∧
    (∫ w in ball 0 R, ‖(z - w)⁻¹‖) ≤ 4 * π * R := by
  let H := fun u : ℂ => (Iio (2*R)).indicator (fun r : ℝ => r⁻¹) ‖u‖
  obtain ⟨i, e⟩ := radial ((norm_nonneg _).trans_lt hz)
  have ia : Integrable (fun w => H (w-z)) := i.comp_sub_right _
  have eq : EqOn (fun w => ‖(z - w)⁻¹‖) (fun w => H (w-z)) (ball 0 R) := by
    intro w hw
    have n : ‖w-z‖ ∈ Iio (2*R) := by
      have hw' : ‖w‖ < R := by simpa using hw
      exact mem_Iio.mpr (by linarith [norm_sub_le w z])
    dsimp only
    rw [norm_inv, norm_sub_rev, show H (w-z) = _ from indicator_of_mem n (fun r => (r : ℝ)⁻¹)]
  constructor
  · refine (integrable_norm_iff (by fun_prop : AEStronglyMeasurable
      (fun w : ℂ => (z-w)⁻¹) (volume.restrict (ball 0 R)))).mp ?_
    exact (ia.integrableOn.congr_fun eq.symm measurableSet_ball)
  · rw [setIntegral_congr_fun measurableSet_ball eq, ← e, ← integral_sub_right_eq_self H z]
    refine setIntegral_le_integral ia (.of_forall fun w => ?_)
    dsimp [H, indicator]
    split <;> positivity

/-- The polar change of variables preserves absolute integrability. -/
lemma polarInt {f : ℂ → ℂ} (mf : Measurable f) (hf : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      Complex.polarCoord.target := by
  have mp : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    simp only [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p => p.1 * (Real.cos p.2 + Real.sin p.2 * I) from funext Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.smul (mf.comp mp)).aestronglyMeasurable, ?_⟩
  have h := (hasFiniteIntegral_iff_norm f).mp hf.2
  rw [← Complex.lintegral_comp_polarCoord_symm] at h
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) h
  filter_upwards [ae_restrict_mem Complex.polarCoord.open_target.measurableSet] with p hp
  rw [Complex.polarCoord_target] at hp
  have pos : 0 < p.1 := hp.1
  simp [abs_of_pos pos, ENNReal.ofReal_mul pos.le, smul_eq_mul]
/-- Step 1. Only the radii below the norm of the pole contribute. The circle
through the pole is one exceptional radius, even if the pole is zero. -/
theorem pull (hz : ‖z‖ < R) : (∫ w in ball 0 R, (z - w)⁻¹) = π * conj z := by
  let f := (ball 0 R).indicator (fun w : ℂ => (z-w)⁻¹)
  have im : Integrable f := (integrable_indicator_iff measurableSet_ball).mpr (bound hz).1
  have ip := polarInt (f := f) (by unfold f; apply Measurable.indicator _ measurableSet_ball; fun_prop) im
  rw [IntegrableOn, Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at ip
  rw [← integral_indicator measurableSet_ball]
  change (∫ w, f w) = _
  rw [← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod _ ip]
  let g := fun r : ℝ => (r : ℂ) * (2 * π / z)
  have ae : ∀ᵐ r : ℝ ∂volume, r ≠ ‖z‖ := by
    rw [ae_iff]; simp
  trans ∫ r in Ioi 0, (Iio ‖z‖).indicator g r
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae ae] with r hr hne
    have pos := mem_Ioi.mp hr
    have eq (θ : ℝ) : f (Complex.polarCoord.symm (r, θ)) =
        if r < R then (z - r * E θ)⁻¹ else 0 := by
      have e : Complex.polarCoord.symm (r, θ) ∈ ball 0 R ↔ r < R := by
        rw [mem_ball, dist_zero_right, norm_polarCoord_symm, abs_of_pos pos]
      simp only [f, indicator, e]
      simp only [Complex.polarCoord_symm_apply, E, ofReal_cos, ofReal_sin, exp_mul_I]
    rw [integral_smul]
    simp_rw [eq]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [ite_eq_left (h.trans hz), inside pos h, real_smul,
        indicator_of_mem (mem_Iio.mpr h), g]
    · rw [indicator_of_notMem (show r ∉ Iio ‖z‖ from not_lt.mpr h.le)]
      by_cases hin : r < R
      · simp only [ite_eq_left hin, outsideCircle h, smul_zero]
      · simp [hin]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  unfold g
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (norm_nonneg z), intervalIntegral.integral_ofReal, integral_id,
    Complex.sq_norm, ofReal_div, ofReal_sub, ofReal_pow, ofReal_zero, ofReal_ofNat, ← mul_conj]
  by_cases n : z = 0
  · simp [n]
  field_simp
  ring

end
end Arche.Lessons.Astra.GeoCurvesCurves1.Disc

