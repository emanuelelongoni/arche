import Arche.Lessons.Surfaces.Sphere
import Arche.Lessons.Brownian.SphereUnique
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace Arche.Lessons.Astra.AnaSphereBallAndSquare2.Slices

open Real Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
open Arche.Lessons.Surfaces.Shared (Vec dot)

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "U" => sphere (0 : E) 1
def surface : Measure U := Measure.toSphere volume

namespace Chart

open Arche.Lessons.Surfaces.Sphere

def radius (x : Vec) : ℝ := √(dot x x)

def cone (s : Set ℝ) : Set Vec := {x | x.2.2 / radius x ∈ s}

lemma radius_nonneg (x : Vec) : 0 ≤ radius x := sqrt_nonneg _

lemma radius_smul (x : Vec) {r : ℝ} (hr : 0 < r) : radius (r • x) = r * radius x := by
  have hn : 0 ≤ dot x x := by
    rcases x with ⟨x, y, z⟩
    unfold dot
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  simp only [radius, Arche.Lessons.Surfaces.Shared.dot_smul,
    Arche.Lessons.Surfaces.Shared.smul_dot]
  rw [← mul_assoc, sqrt_mul (mul_nonneg hr.le hr.le), sqrt_mul_self hr.le]

lemma isCone (s : Set ℝ) : Cone (cone s) := by
  intro r hr x
  change r * x.2.2 / radius (r • x) ∈ s ↔ _
  rw [radius_smul x hr, mul_div_mul_left _ _ hr.ne']
  rfl

lemma cone_measurable {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (cone s) := by
  apply (show Measurable (fun x : Vec => x.2.2 / radius x) by
    unfold radius dot
    fun_prop) hs

lemma cos_image : cos '' Ioo 0 π = Ioo (-1 : ℝ) 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h₁ := strictAntiOn_cos (show 0 ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (Ioo_subset_Icc_self ht) ht.1
    have h₂ := strictAntiOn_cos (Ioo_subset_Icc_self ht)
      (show π ∈ Icc 0 π from ⟨pi_pos.le, le_rfl⟩) ht.2
    simpa using And.intro h₂ h₁
  · intro hu
    exact ⟨arccos u, ⟨arccos_pos.mpr hu.2, arccos_lt_pi.mpr hu.1⟩,
      cos_arccos hu.1.le hu.2.le⟩

lemma direction_volume {s : Set ℝ} (hs : MeasurableSet s) :
    volume (cone s ∩ B) = ENNReal.ofReal (1 / 3) *
      (ENNReal.ofReal (2 * π) * volume (Ioo (-1 : ℝ) 1 ∩ s)) := by
  rw [volume_cone (cone_measurable hs) (isCone s)]
  congr 1
  have region : Q ∩ S 1 ⁻¹' cone s = Ioo (-π) π ×ˢ (Ioo 0 π ∩ cos ⁻¹' s) := by
    ext p
    have hr : radius (S 1 p) = 1 := by simp [radius, S_sq]
    simp only [mem_inter_iff, mem_preimage, cone, mem_ofPred_eq, hr, div_one]
    simp [Q, S, and_assoc]
  rw [region, Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  rw [mul_comm]
  congr 1
  have sub := lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
    (f := Real.cos) (f' := fun t => -Real.sin t) (s := Ioo 0 π)
    measurableSet_Ioo (fun t _ => (hasDerivAt_cos t).hasDerivWithinAt)
    (strictAntiOn_cos.antitoneOn.mono Ioo_subset_Icc_self) (s.indicator 1)
  rw [cos_image, lintegral_indicator hs, Measure.restrict_restrict hs] at sub
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, neg_neg, inter_comm s] at sub
  rw [sub, inter_comm (Ioo (0 : ℝ) π), ← Measure.restrict_restrict (continuous_cos.measurable hs),
    ← lintegral_indicator (continuous_cos.measurable hs)]
  apply lintegral_congr
  intro t
  by_cases ht : cos t ∈ s <;> simp [ht]

end Chart

def xyz (x : E) : Vec := (x 0, x 1, x 2)

lemma xyz_measurePreserving : MeasurePreserving xyz volume volume := by
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h₂ := volume_preserving_finTwoArrow ℝ
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod h₂).comp
    (h₁.comp (PiLp.volume_preserving_ofLp (Fin 3)))

lemma xyz_radius (x : E) : Chart.radius (xyz x) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Chart.radius, xyz, dot, Fin.sum_univ_three, Real.norm_eq_abs, pow_two]

def axis (a : E) (x : U) : ℝ := ⟪a, x.1⟫

lemma axis_measurable (a : E) : Measurable (axis a) :=
  (show Continuous (axis a) by unfold axis; fun_prop).measurable

def raySet (a : E) (s : Set ℝ) : Set E :=
  {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ⟪a, x⟫ / ‖x‖ ∈ s}

lemma raySet_measurable (a : E) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (raySet a s) := by
  have m : Measurable (fun x : E => ‖x‖) := continuous_norm.measurable
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) m).inter
    ((measurableSet_lt m (measurable_const (a := (1 : ℝ)))).inter
      ((by fun_prop : Measurable fun x : E => ⟪a, x⟫ / ‖x‖) hs))

lemma polar_ray (a : E) {s : Set ℝ} (hs : MeasurableSet s) :
    surface (axis a ⁻¹' s) = 3 * volume (raySet a s) := by
  rw [surface, Measure.toSphere_apply' _ (axis_measurable a hs), finrank_euclideanSpace_fin]
  change (3 : ℝ≥0∞) * _ = 3 * _
  congr 2
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hn : ‖r • y.1‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp y.2, mul_one, Real.norm_of_nonneg hr.1.le]
    change 0 < ‖r • y.1‖ ∧ ‖r • y.1‖ < 1 ∧ ⟪a, r • y.1⟫ / ‖r • y.1‖ ∈ s
    rw [hn]
    refine ⟨hr.1, hr.2, ?_⟩
    simpa [real_inner_smul_right, mul_div_cancel_left₀ _ hr.1.ne', axis] using hy
  · rintro ⟨hx, hx₁, ht⟩
    let y : U := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx.ne']⟩
    refine ⟨‖x‖, ⟨hx, hx₁⟩, y.1, ⟨y, ?_, rfl⟩, ?_⟩
    · simpa [axis, y, real_inner_smul_right, div_eq_mul_inv, mul_comm] using ht
    · simp [y, smul_smul, mul_inv_cancel₀ hx.ne']

def north : E := EuclideanSpace.single (2 : Fin 3) 1

lemma north_norm : ‖north‖ = 1 := by simp [north]

lemma north_ray (s : Set ℝ) :
    raySet north s = xyz ⁻¹' (Chart.cone s ∩ Arche.Lessons.Surfaces.Sphere.B) \ {0} := by
  ext x
  have hinner : ⟪north, x⟫ = x 2 := by simp [north, EuclideanSpace.inner_single_left]
  have hball : xyz x ∈ Arche.Lessons.Surfaces.Sphere.B ↔ ‖x‖ < 1 := by
    have hsq : dot (xyz x) (xyz x) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [xyz, dot, Fin.sum_univ_three, Real.norm_eq_abs, pow_two]
    change dot (xyz x) (xyz x) < 1 ↔ _
    rw [hsq]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  simp only [raySet, mem_ofPred_eq, mem_sdiff, mem_preimage, mem_inter_iff,
    hball, Chart.cone, xyz_radius, hinner, mem_singleton_iff, ← norm_pos_iff]
  exact ⟨fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩, fun h => ⟨h.2, h.1.2, h.1.1⟩⟩

lemma ray_volume (a : U) {s : Set ℝ} (hs : MeasurableSet s) :
    volume (raySet a.1 s) = volume (Chart.cone s ∩ Arche.Lessons.Surfaces.Sphere.B) := by
  obtain ⟨L, hL⟩ := Arche.Lessons.Brownian.SphereUnique.exists_rotation
    (north_norm.trans (mem_sphere_zero_iff_norm.mp a.2).symm)
  have he : L ⁻¹' raySet a.1 s = raySet north s := by
    ext x
    have hi : ⟪a.1, L x⟫ = ⟪north, x⟫ := by rw [← hL, L.inner_map_map]
    simp [raySet, hi]
  rw [← L.measurePreserving.measure_preimage (raySet_measurable a.1 hs).nullMeasurableSet,
    he, north_ray, measure_sdiff_null (measure_singleton 0)]
  exact xyz_measurePreserving.measure_preimage
    ((Chart.cone_measurable hs).inter
      Arche.Lessons.Surfaces.Sphere.B_open.measurableSet).nullMeasurableSet

theorem height_measure (a : U) :
    surface.map (axis a.1) = ENNReal.ofReal (2 * π) • volume.restrict (Icc (-1 : ℝ) 1) := by
  ext s hs
  have factor : (3 : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have endpoints : volume (Ioo (-1 : ℝ) 1 ∩ s) = volume (Icc (-1 : ℝ) 1 ∩ s) := by
    rw [inter_comm _ s, ← Measure.restrict_apply hs, restrict_Ioo_eq_restrict_Icc,
      Measure.restrict_apply hs, inter_comm]
  rw [Measure.map_apply (axis_measurable _) hs, polar_ray _ hs, ray_volume a hs,
    Chart.direction_volume hs, ← mul_assoc, factor, one_mul, endpoints,
    smul_apply, smul_eq_mul, Measure.restrict_apply hs, inter_comm s]

abbrev Interval := Icc (-1 : ℝ) 1

def length : Measure Interval := volume.comap Subtype.val

def height (a : U) (x : U) : Interval := ⟨axis a.1 x, by
  have h := abs_real_inner_le_norm a.1 x.1
  rw [mem_sphere_zero_iff_norm.mp a.2, mem_sphere_zero_iff_norm.mp x.2, one_mul] at h
  exact abs_le.mp h⟩

lemma height_measurable (a : U) : Measurable (height a) :=
  (axis_measurable a.1).subtype_mk

lemma interval_measure (a : U) :
    surface.map (height a) = ENNReal.ofReal (2 * π) • length := by
  have emb := MeasurableEmbedding.subtypeVal (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
  apply emb.map_injective
  rw [Measure.map_map emb.measurable (height_measurable a), Measure.map_smul _ emb.measurable.aemeasurable,
    length, map_comap_subtypeVal measurableSet_Icc]
  exact height_measure a

theorem nonnegative (a : U) (k : Interval → ℝ≥0∞) (hk : Measurable k) :
    (∫⁻ y, k (height a y) ∂surface) = ENNReal.ofReal (2 * π) * ∫⁻ t, k t ∂length := by
  rw [← lintegral_map hk (height_measurable a), interval_measure, lintegral_smul_measure]
  rfl

theorem complex (a : U) (k : Interval → ℂ) (hk : Measurable k) (hi : Integrable k length) :
    Integrable (k ∘ height a) surface ∧
      (∫ y, k (height a y) ∂surface) = (2 * π : ℝ) • ∫ t, k t ∂length := by
  have hn : 0 ≤ 2 * π := by positivity
  have h : Integrable k (surface.map (height a)) := by
    rw [interval_measure, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]
    exact hi
  refine ⟨(integrable_map_measure hk.aestronglyMeasurable (height_measurable a).aemeasurable).mp h, ?_⟩
  rw [← integral_map (height_measurable a).aemeasurable hk.aestronglyMeasurable,
    interval_measure, integral_smul_measure, ENNReal.toReal_ofReal hn]

/-- ana.sphere.slices.proof. Both integral formulas, every closed slice, and the total area. -/
theorem certificate :
    (∀ a k, Measurable k →
      (∫⁻ y, k (height a y) ∂surface) = ENNReal.ofReal (2 * π) * ∫⁻ t, k t ∂length) ∧
    (∀ a (k : Interval → ℂ), Measurable k → Integrable k length →
      Integrable (k ∘ height a) surface ∧
      (∫ y, k (height a y) ∂surface) = (2 * π : ℝ) • ∫ t, k t ∂length) ∧
    (∀ (a : U) (c d : ℝ), -1 ≤ c → c ≤ d → d ≤ 1 →
      surface (axis a.1 ⁻¹' Icc c d) = ENNReal.ofReal (2 * π * (d - c))) ∧
    surface univ = ENNReal.ofReal (4 * π) := by
  refine ⟨nonnegative, complex, ?_, ?_⟩
  · intro a c d hc hcd hd
    rw [← Measure.map_apply (axis_measurable _) measurableSet_Icc, height_measure,
      smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hc hd), Real.volume_Icc]
    exact (ENNReal.ofReal_mul (show 0 ≤ 2 * π by positivity)).symm
  · let a : U := ⟨north, mem_sphere_zero_iff_norm.mpr north_norm⟩
    have h := congrArg (fun m : Measure ℝ => m univ) (height_measure a)
    rw [Measure.map_apply (axis_measurable _) MeasurableSet.univ, preimage_univ,
      smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)] at h
    convert h using 2
    ring

end

end Arche.Lessons.Astra.AnaSphereBallAndSquare2.Slices
