import Arche.Lessons.Astra.GeoCurvesCurves1.Disc
import Arche.Lessons.Astra.GeoCurvesCurves1.Trace
import Arche.Lessons.Astra.GeoCurvesCurves1.Coordinates

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Area
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves

variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

set_option maxHeartbeats 600000 in
theorem exchange (p : Closed γ a b) :
    Integrable (wind γ a b) ∧ along conj γ a b = 2 * I * ∫ w, wind γ a b w := by
  obtain ⟨le, i, _⟩ := regular p
  obtain ⟨R, _, hR, out⟩ := Trace.far p
  let B := ball (0:ℂ) R
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let ν : Measure ℂ := volume.restrict B
  have iv : Integrable (deriv γ) μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp i
  have mg : AEMeasurable γ μ :=
    ((p.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  let k := fun (t : ℝ) (w : ℂ) => (γ t - w)⁻¹ * deriv γ t
  have mk : AEStronglyMeasurable (Function.uncurry k) (μ.prod ν) :=
    ((mg.comp_fst.sub measurable_snd.aemeasurable).inv.mul iv.aemeasurable.comp_fst).aestronglyMeasurable
  have ae : ∀ᵐ t ∂μ, t ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have ik : Integrable (Function.uncurry k) (μ.prod ν) := by
    refine (integrable_prod_iff mk).mpr ⟨?_, ?_⟩
    · filter_upwards [ae] with t ht
      have i₁ : Integrable (fun z => (γ t - z)⁻¹) ν := (Disc.bound (hR t ht)).1
      exact i₁.mul_const (deriv γ t)
    · refine (iv.norm.const_mul (4 * π * R)).mono' mk.norm.integral_prod_right' ?_
      filter_upwards [ae] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Function.uncurry_def, k, norm_mul, integral_mul_const]
      exact mul_le_mul_of_nonneg_right (Disc.bound (hR t ht)).2 (norm_nonneg _)
  have w (z : ℂ) : wind γ a b z = (2 * π * I)⁻¹ * ∫ t, k t z ∂μ := by
    rw [wind, along, intervalIntegral.integral_of_le le]
  have ind : B.indicator (wind γ a b) = wind γ a b := by
    funext z
    by_cases h : z ∈ B
    · rw [indicator_of_mem h]
    · have h' : R ≤ ‖z‖ := by simpa [B] using h
      rw [indicator_of_notMem h, out z h']
  constructor
  · rw [← ind, integrable_indicator_iff (show MeasurableSet B from measurableSet_ball)]
    rw [show wind γ a b = _ from funext w]
    exact ik.integral_prod_right.const_mul (2 * π * I)⁻¹
  have rhs : (∫ w, wind γ a b w) = (2 * π * I)⁻¹ * ∫ t, ∫ z, k t z ∂ν ∂μ := by
    rw [← ind, integral_indicator (show MeasurableSet B from measurableSet_ball),
      integral_integral_swap ik, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall w)
  have inner : (∫ t, ∫ z, k t z ∂ν ∂μ) = π * along conj γ a b := by
    rw [along, intervalIntegral.integral_of_le le, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae] with t ht
    dsimp only [ν, B, k]
    rw [integral_mul_const, Disc.pull (hR _ ht), mul_assoc]
  rw [rhs, inner]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := I_ne_zero
  field_simp
/-- Part (a), for every closed piecewise C¹ path, with no injectivity assumption. -/
theorem signed (p : Closed γ a b) :
    volume (trace γ a b) = 0 ∧
    (∃ R : ℝ, 0 < R ∧ ∀ z, R ≤ ‖z‖ → wind γ a b z = 0) ∧
    Integrable (wind γ a b) ∧
    xdy γ a b = -ydx γ a b ∧ xdy γ a b = (1/2) * detInt γ a b ∧
    (xdy γ a b : ℂ) = ∫ w, wind γ a b w ∧
    xdy γ a b = ∫ w, (wind γ a b w).re := by
  obtain ⟨R,hR,_,out⟩ := Trace.far p
  obtain ⟨i,e⟩ := exchange p
  obtain ⟨s,t,r,j⟩ := Coordinates.identities p
  have two : detInt γ a b = 2 * xdy γ a b := by linarith
  have z : along conj γ a b = 2 * I * (xdy γ a b : ℂ) := by
    apply Complex.ext <;> simp [r,j,two]
  have claim := mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (z.symm.trans e)
  refine ⟨Trace.null p, ⟨R,hR,out⟩, i, s, by linarith, claim, ?_⟩
  have re : (∫ w, (wind γ a b w).re) = (∫ w, wind γ a b w).re := integral_re i
  rw [re, ← claim, ofReal_re]

end
end Arche.Lessons.Astra.GeoCurvesCurves1.Area

