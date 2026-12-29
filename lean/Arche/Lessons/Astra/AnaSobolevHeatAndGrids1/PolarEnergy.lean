import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sector
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! Radial integration of a single angular mode. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.PolarEnergy

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared Sector
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open Real (circleAverage pi_pos)


variable {R : ℝ} {g : ℂ → ℝ}

lemma mean_at (g : ℂ → ℝ) (r : ℝ) : circleAverage g 0 r =
    (2 * Real.pi)⁻¹ * ∫ t in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (r,t)) := by
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun t => g (circleMap 0 r t)),
    zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -Real.pi ≤ Real.pi),
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, smul_eq_mul]
  simp [circleMap_zero, Complex.exp_mul_I]

/-- Fubini in the polar rectangle. In particular a finite area integral
gives integrability of `r` times the angular mean down to 0. -/
lemma polar (h : IntegrableOn g (disc R)) :
    IntegrableOn (fun r : ℝ => r * circleAverage g 0 r) (Ioo 0 R) := by
  let S := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi
  have t : S ⊆ polarCoord.target := fun p hp => ⟨hp.1.1,hp.2⟩
  let T := Complex.measurableEquivRealProd.symm
  have m : T '' (polarCoord.symm '' S) ⊆ disc R := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change Complex.polarCoord.symm p ∈ disc R
    have e : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
    exact ⟨mem_ball_zero_iff.mpr (e.trans_lt hp.1.2), norm_pos_iff.mp (e.symm ▸ hp.1.1)⟩
  have e := ((Complex.volume_preserving_equiv_real_prod.symm).integrableOn_image
    T.measurableEmbedding).mp (h.mono_set m)
  have a := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet S)
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono t) _).mp e
  have b : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (Complex.polarCoord.symm p)) S := by
    refine a.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo :
      MeasurableSet S)] with p hp
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1]
    rfl
  unfold IntegrableOn S at b
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at b
  refine (b.integral_prod_left.const_mul (2 * Real.pi)⁻¹).congr ?_
  filter_upwards with r
  rw [integral_const_mul, mean_at]
  ring

lemma average_sq (c : ContinuousOn g (sphere 0 |R|)) :
    (circleAverage g 0 R) ^ 2 ≤ circleAverage (fun z => g z ^ 2) 0 R := by
  let t := circleAverage g 0 R
  have h := Real.circleAverage_mono
    (show CircleIntegrable (fun z => (2 * t) • g z) 0 R from
      (show ContinuousOn (fun z => (2 * t) • g z) (sphere 0 |R|) from
        (continuousOn_const (c := 2*t)).smul c).circleIntegrable')
    (show CircleIntegrable (fun z => g z ^ 2 + t ^ 2) 0 R from
      ((c.pow 2).add (continuousOn_const (c := t ^ 2))).circleIntegrable')
    (fun z _ => by rw [smul_eq_mul]; nlinarith [sq_nonneg (g z - t)])
  rw [Real.circleAverage_fun_smul, smul_eq_mul,
    Real.circleAverage_fun_add (f₁ := fun z => g z ^ 2) (f₂ := fun _ => t ^ 2)
      (c.pow 2).circleIntegrable' continuousOn_const.circleIntegrable',
    Real.circleAverage_const] at h
  unfold t at h
  linarith

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.PolarEnergy
