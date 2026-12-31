import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Height

/-! Antipodal symmetry for area integrals with a null equatorial boundary. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Hemisphere

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared
open Arche.Lessons.Astra.AnaSphereBallAndSquare2
open scoped Pointwise


def antipode (x : S) : S := ⟨-x.val, by simp⟩

lemma anti_cont : Continuous antipode := continuous_subtypeVal.neg.subtype_mk _

lemma invariant : σ.map antipode = σ := by
  ext s hs
  rw [Measure.map_apply anti_cont.measurable hs, σ, Measure.toSphere_apply' _
    (anti_cont.measurable hs), Measure.toSphere_apply' _ hs]
  let R : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he : Ioo (0:ℝ) 1 • (Subtype.val '' (antipode ⁻¹' s)) =
      R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    change x ∈ _ ↔ -x ∈ Ioo (0:ℝ) 1 • (Subtype.val '' s)
    constructor
    · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨t,ht,(antipode y).val,⟨antipode y,hy,rfl⟩,by simp [antipode]⟩
    · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,eq⟩
      refine ⟨t,ht,(antipode y).val,⟨antipode y,?_,rfl⟩,?_⟩
      · change antipode (antipode y) ∈ s
        rwa [show antipode (antipode y) = y by ext; simp [antipode]]
      · change t • y.val = -x at eq
        simp [antipode,eq]
  have hv (A : Set E) : volume (R ⁻¹' A) = volume A :=
    R.measurePreserving.measure_preimage_equiv (f := R.toMeasurableEquiv) A
  rw [he, hv]

lemma equator (a : S) : σ {x | height a x = 0} = 0 := by
  have h : σ (height a ⁻¹' Icc 0 0) = ENNReal.ofReal (2 * Real.pi * (0-0)) :=
    Slices.certificate.2.2.1 a 0 0 (by norm_num) le_rfl (by norm_num)
  rw [Icc_self, sub_self, mul_zero, ENNReal.ofReal_zero] at h
  exact h

lemma finite {f : S → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma half (a : S) {f : S → ℝ} (hf : Continuous f) (he : ∀ x, f (antipode x) = f x) :
    avg a 0 f = (∫ x, f x ∂σ) / (4 * Real.pi) := by
  have hae : antipode ⁻¹' cap a 0 =ᵐ[σ] (cap a 0)ᶜ := by
    have hne : ∀ᵐ x ∂σ, height a x ≠ 0 := by
      rw [ae_iff]
      simpa using equator a
    filter_upwards [hne] with x hx
    simp only [mem_preimage,cap,mem_ofPred_eq,mem_compl_iff,antipode,height,inner_neg_right]
    unfold height at hx
    constructor
    · intro hy hh
      exact hx (le_antisymm (by linarith) hh)
    · intro hy; linarith
  have h := setIntegral_map (μ := σ) (measurable_cap a 0) hf.aestronglyMeasurable
    anti_cont.measurable.aemeasurable
  simp_rw [invariant,he] at h
  rw [setIntegral_congr_set hae] at h
  have hu := integral_add_compl (measurable_cap a 0) (finite hf)
  rw [← h] at hu
  rw [avg, area a (by norm_num) (by norm_num), ← hu]
  ring

lemma full (a : S) : (∫ x, height a x ^ 2 ∂σ) = 4 * Real.pi / 3 := by
  have he := slice a (le_refl (-1)) (by norm_num) (fun t => t^2) (by fun_prop)
  have hc : cap a (-1) = univ := eq_univ_of_forall fun x => (height_mem a x).1
  rw [hc, setIntegral_univ, integral_pow] at he
  rw [he]
  norm_num
  ring

lemma square (i : Fin 3) : (∫ x : S, (x.val i) ^ 2 ∂σ) = 4 * Real.pi / 3 := by
  simpa only [height_axis] using full (axis i)

def diagonal : S := ⟨WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2, (0:ℝ)], by
  rw [mem_sphere_zero_iff_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]⟩

lemma product (x : S) :
    X x * Y x = height diagonal x ^ 2 - (X x ^ 2 + Y x ^ 2) / 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp [height, diagonal, X, Y, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination -(x.val 0 + x.val 1)^2 / 4 * h

lemma x2 : Integrable (fun x => X x ^ 2) σ := finite (by unfold X; fun_prop)
lemma y2 : Integrable (fun x => Y x ^ 2) σ := finite (by unfold Y; fun_prop)
lemma z2 : Integrable (fun x => Z x ^ 2) σ := finite (by unfold Z; fun_prop)

lemma xy_zero : (∫ x, X x * Y x ∂σ) = 0 := by
  simp_rw [product]
  have hi : Integrable (fun x => X x ^ 2 + Y x ^ 2) σ := x2.add y2
  have hd : Integrable (fun x => height diagonal x ^ 2) σ := finite ((height_cont diagonal).pow 2)
  rw [integral_sub hd (hi.div_const 2), integral_div,
    integral_add x2 y2, full]
  unfold X Y
  rw [square, square]
  ring

theorem half_globes_miss :
    (∀ a, avg a 0 (fun x => X x * Y x) = 0) ∧
    avg north 0 Z = 1/2 ∧ ¬(∀ a, avg a 0 Z = 0) ∧
    (∀ a, avg a 0 (fun x => X x ^ 2 - Z x ^ 2) = 0) ∧
    (∀ a, avg a 0 (fun x => Z x ^ 2) = 1/3) ∧
    ¬(∀ a, avg a 0 (fun x => Z x ^ 2) = 0) := by
  have hz (a : S) : avg a 0 (fun x => Z x ^ 2) = 1/3 := by
    rw [half a (by unfold Z; fun_prop) (by intro x; simp [antipode,Z])]
    unfold Z
    rw [square]
    have := Real.pi_ne_zero
    field_simp
  refine ⟨fun a => ?_,Height.average_height.1,fun h => ?_,fun a => ?_,hz,fun h => ?_⟩
  · rw [half a (by unfold X Y; fun_prop) (by intro x; simp [antipode,X,Y]),xy_zero,zero_div]
  · have := Height.average_height.1
    rw [h] at this
    norm_num at this
  · rw [half a (by unfold X Z; fun_prop) (by intro x; simp [antipode,X,Z]),integral_sub x2 z2]
    unfold X Z
    rw [square, square, sub_self, zero_div]
  · have := hz north
    rw [h] at this
    norm_num at this

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Hemisphere
