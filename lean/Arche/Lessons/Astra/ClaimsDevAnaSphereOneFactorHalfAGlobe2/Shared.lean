import Mathlib
import Arche.Lessons.Astra.AnaSphereBallAndSquare2.Slices

/-! Sphere coordinates, closed caps and the normalized area integral. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.AnaSphereBallAndSquare2


abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := sphere (0 : E) 1
abbrev σ : Measure S := (volume : Measure E).toSphere

def X (p : S) := p.val 0
def Y (p : S) := p.val 1
def Z (p : S) := p.val 2

def axis (i : Fin 3) : S := ⟨EuclideanSpace.single i 1, by simp⟩
def north := axis 2
def height (a x : S) : ℝ := ⟪a.val, x.val⟫

lemma height_axis (i : Fin 3) (x : S) : height (axis i) x = x.val i := by
  simp [height, axis, EuclideanSpace.inner_single_left]

lemma height_cont (a : S) : Continuous (height a) := by unfold height; fun_prop
lemma height_mem (a x : S) : height a x ∈ Icc (-1 : ℝ) 1 := (Slices.height a x).property

def cap (a : S) (c : ℝ) := {x : S | c ≤ height a x}
lemma measurable_cap (a : S) (c : ℝ) : MeasurableSet (cap a c) :=
  measurableSet_le measurable_const (height_cont a).measurable

def avg (a : S) (c : ℝ) (f : S → ℝ) := (∫ x in cap a c, f x ∂σ) / σ.real (cap a c)

lemma cap_eq (a : S) (c : ℝ) : cap a c = height a ⁻¹' Icc c 1 := by
  ext x
  exact ⟨fun h => ⟨h, (height_mem a x).2⟩, fun h => h.1⟩

lemma area (a : S) {c : ℝ} (hc : -1 ≤ c) (hd : c ≤ 1) :
    σ.real (cap a c) = 2 * Real.pi * (1 - c) := by
  rw [measureReal_def, cap_eq]
  have h : σ (height a ⁻¹' Icc c 1) = ENNReal.ofReal (2 * Real.pi * (1 - c)) :=
    Slices.certificate.2.2.1 a c 1 hc hd le_rfl
  rw [h, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hd))]

lemma slice (a : S) {c : ℝ} (hc : -1 ≤ c) (hd : c ≤ 1) (u : ℝ → ℝ) (hu : Continuous u) :
    (∫ x in cap a c, u (height a x) ∂σ) = 2 * Real.pi * ∫ t in c..1, u t := by
  have hm : σ.map (height a) = ENNReal.ofReal (2 * Real.pi) • volume.restrict (Icc (-1 : ℝ) 1) :=
    Slices.height_measure a
  rw [cap_eq, ← setIntegral_map measurableSet_Icc hu.aestronglyMeasurable
      (height_cont a).measurable.aemeasurable, hm, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc hc le_rfl),
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hd]

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared
