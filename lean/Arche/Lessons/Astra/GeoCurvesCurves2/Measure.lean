import Arche.Lessons.Astra.GeoCurvesCurves2.Lobes

namespace Arche.Lessons.Astra.GeoCurvesCurves2.Measure
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves2.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side
open Arche.Lessons.Astra.GeoCurvesCurves2.Lobes
variable {z w : ℂ} {t : ℝ}

/-- The antiderivative is continuous through x = 1. Its derivative is needed
only on the open interval. -/
lemma width : (∫ x in Ioo (0:ℝ) 1, H x - -H x) = 2/3 := by
  let G := fun x : ℝ => -(2/3) * √(1-x^2)^3
  have d (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt G (H x - -H x) x := by
    have e : HasDerivAt (fun x : ℝ => 1-x^2) (-(2*x)) x := by
      convert ((hasDerivAt_id' x).pow 2).const_sub 1 using 1
      ring
    have n : √(1-x^2) ≠ 0 := (Real.sqrt_pos.mpr (unit hx)).ne'
    refine (((e.sqrt (unit hx).ne').pow 3).const_mul (-(2/3))).congr_deriv ?_
    dsimp [H]
    field_simp
    ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (show ContinuousOn G (Icc 0 1) by unfold G; fun_prop) d
      ((cH.sub cH.neg).intervalIntegrable _ _)]
  norm_num [G]

lemma areaR : volume R = ENNReal.ofReal (2/3) := by
  let D := regionBetween (fun x => -H x) H (Ioo 0 1)
  have e : R = measurableEquivRealProd ⁻¹' D := by
    ext z
    rw [right]
    rfl
  have m : MeasurableSet D := measurableSet_regionBetween cH.neg.measurable cH.measurable
    measurableSet_Ioo
  have i : IntegrableOn H (Ioo 0 1) := cH.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [e, volume_preserving_equiv_real_prod.measure_preimage m.nullMeasurableSet,
    Measure.volume_eq_prod]
  unfold D
  have calcV := volume_regionBetween_eq_integral (μ := volume)
    (show IntegrableOn (fun x => -H x) (Ioo 0 1) from i.neg) i
    measurableSet_Ioo (fun x hx => neg_le_self (positive hx).le)
  exact calcV.trans (congrArg ENNReal.ofReal width)

lemma areaL : volume L = ENNReal.ofReal (2/3) := by
  have e : L = (Neg.neg : ℂ → ℂ) ⁻¹' R := by ext z; exact neg_right.symm
  rw [e,volume.measure_preimage_neg,areaR]

lemma both : volume (R ∪ L) = ENNReal.ofReal (4/3) := by
  rw [measure_union separate openL.measurableSet,areaR,areaL,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
end
end Arche.Lessons.Astra.GeoCurvesCurves2.Measure

