import Arche.Lessons.Fractals.Projections
import Mathlib

open Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal Topology
open Arche.Lessons.Fractals.Projections

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Energy
noncomputable section

theorem pointMass (μ : Measure Plane) (x : Plane) (hx : 0 < μ {x}) {t : ℝ} (ht : 0 < t) :
    energy t μ = ∞ := by
  have atom (f : Plane → ℝ≥0∞) (h : f x = ∞) : (∫⁻ y, f y ∂μ) = ∞ := by
    have hh := setLIntegral_le_lintegral (μ := μ) (s := {x}) f
    rw [lintegral_singleton, h, ENNReal.top_mul hx.ne'] at hh
    exact top_unique hh
  apply atom
  apply atom
  rw [edist_self, ENNReal.zero_rpow_of_neg (neg_neg_of_pos ht)]

abbrev length : Measure ℝ := volume.restrict (Ioo 0 1)

private theorem finite {t : ℝ} (ht : 0 < t) (h1 : t < 1) : energy t length < ∞ := by
  have fin : length univ ≠ ∞ := measure_ne_top _ _
  obtain ⟨B, hB, bound⟩ := potential (c := 1) fin ht h1 (by
    intro U _
    simpa using ((Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Ioo 0 1) U).trans
      (Real.volume_le_diam U)))
  exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENNReal.mul_ne_top hB fin)
    ((lintegral_mono bound).trans_eq (lintegral_const B)))

private theorem divergent {t : ℝ} (h1 : 1 ≤ t) : energy t length = ∞ := by
  have inner (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      (∫⁻ y, edist x y ^ (-t) ∂length) = ∞ := by
    have trans := ((measurePreserving_add_right volume x).restrict_preimage
      (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)).lintegral_comp
        (show Measurable (fun y => edist x y ^ (-t)) by fun_prop)
    unfold length
    rw [← trans]
    have sub : Ioo (0:ℝ) (1-x) ⊆ (fun y => y + x) ⁻¹' Ioo 0 1 := by
      intro y hy
      exact ⟨add_pos hy.1 hx.1, (lt_sub_iff_add_lt.mp hy.2)⟩
    apply top_unique
    refine le_trans ?_ (lintegral_mono_set sub)
    have he : (∫⁻ y in Ioo (0:ℝ) (1-x), edist x (y+x) ^ (-t)) =
        ∫⁻ y in Ioo (0:ℝ) (1-x), ENNReal.ofReal (y ^ (-t)) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [edist_dist, dist_comm, Real.dist_eq, add_sub_cancel_right,
        abs_of_pos hy.1, ENNReal.ofReal_rpow_of_pos hy.1]
    rw [he]
    by_contra! h
    have hi : IntegrableOn (fun y : ℝ => y ^ (-t)) (Ioo 0 (1-x)) := by
      refine ⟨by apply Measurable.aestronglyMeasurable; fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr h⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact Real.rpow_nonneg hy.1.le _
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hx.2)).mp hi
    linarith
  have h : energy t length = ∫⁻ _x, (∞ : ℝ≥0∞) ∂length := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact inner x hx
  rw [h, lintegral_const, ENNReal.top_mul]
  simp [length, Real.volume_Ioo]

theorem finiteEnergies :
    energy (1/2) length < ∞ ∧ energy (9/10) length < ∞ ∧
    energy 1 length = ∞ ∧ energy (3/2) length = ∞ :=
  ⟨finite (by norm_num) (by norm_num), finite (by norm_num) (by norm_num),
    divergent le_rfl, divergent (by norm_num)⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight2.Energy
