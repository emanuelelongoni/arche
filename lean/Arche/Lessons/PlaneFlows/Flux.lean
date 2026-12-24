import Arche.Lessons.PlaneFlows.Jump
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Step 3 of `ana.plane-flows.inside.proof`: the line integral of a function with compact support
is an area integral with the winding number. The certificate is in `Inside.lean`. -/

open Set Filter Topology Metric Complex MeasureTheory
namespace Arche.Lessons.PlaneFlows.Flux
open Shared Jump

/-- `∂̄φ = ½(∂φ/∂x₁ + i ∂φ/∂x₂)`. -/
noncomputable def dbar (φ : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I) / 2

section Pompeiu
set_option linter.unusedSectionVars false
variable {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
include hφ

lemma cont_fderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero

lemma cont_dbar : Continuous (dbar φ) := by
  have := cont_fderiv hφ
  unfold dbar; fun_prop

include hc

lemma bound : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → φ z = 0 ∧ fderiv ℝ φ z = 0 := by
  obtain ⟨M, hM⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨|M| + 1, by positivity, fun z hz => ?_⟩
  have h : z ∉ tsupport φ := fun h => by linarith [hM z h, le_abs_self M]
  exact ⟨image_eq_zero_of_notMem_tsupport h, by
    have := (notMem_tsupport_iff_eventuallyEq.1 h).fderiv_eq (𝕜 := ℝ)
    rw [this]; exact fderiv_const_apply 0⟩

/-- The point `e^{iτ}`. -/
noncomputable def dir (τ : ℝ) : ℂ := Real.cos τ + Real.sin τ * I

omit hφ hc in
lemma dir_cont : Continuous dir := by unfold dir; fun_prop

omit hφ hc in
lemma dir_norm (τ : ℝ) : ‖dir τ‖ = 1 := by
  unfold dir; rw [ofReal_cos, ofReal_sin, ← exp_mul_I, norm_exp_ofReal_mul_I]

omit hφ hc in
lemma dir_ne (τ : ℝ) : dir τ ≠ 0 := norm_ne_zero_iff.1 (by rw [dir_norm]; exact one_ne_zero)

omit hφ hc in
lemma dir_deriv (τ : ℝ) : HasDerivAt dir (I * dir τ) τ := by
  have := ((Real.hasDerivAt_cos τ).ofReal_comp).add
    ((Real.hasDerivAt_sin τ).ofReal_comp.mul_const I)
  refine this.congr_deriv ?_
  unfold dir
  push_cast
  linear_combination -(Complex.sin τ) * I_sq

omit hφ hc in
/-- The operator in polar coordinates. -/
lemma dbar_polar (z : ℂ) (τ : ℝ) : dbar φ z / dir τ =
    (fderiv ℝ φ z (dir τ) + I * fderiv ℝ φ z (I * dir τ)) / 2 := by
  have e1 : dir τ = Real.cos τ • (1:ℂ) + Real.sin τ • I := by
    simp [dir]
  have e2 : I * dir τ = (-Real.sin τ) • (1:ℂ) + Real.cos τ • I := by
    simp only [dir, real_smul]; push_cast; linear_combination (Complex.sin τ) * I_sq
  have d1 : fderiv ℝ φ z (dir τ) = Real.cos τ * fderiv ℝ φ z 1 + Real.sin τ * fderiv ℝ φ z I := by
    rw [e1, map_add, map_smul, map_smul, real_smul, real_smul]
  have d2 : fderiv ℝ φ z (I * dir τ) =
      ((-Real.sin τ : ℝ) : ℂ) * fderiv ℝ φ z 1 + Real.cos τ * fderiv ℝ φ z I := by
    rw [e2, map_add, map_smul, map_smul, real_smul, real_smul]
  rw [div_eq_iff (dir_ne τ), d1, d2]
  simp only [dbar, dir]
  have := Real.sin_sq_add_cos_sq τ
  have : (Real.sin τ : ℂ)^2 + (Real.cos τ : ℂ)^2 = 1 := by exact_mod_cast this
  push_cast at this ⊢
  linear_combination (-(fderiv ℝ φ z 1 + I * fderiv ℝ φ z I)/2) * this +
    ((fderiv ℝ φ z 1) * Complex.sin τ ^ 2 - Complex.sin τ * Complex.cos τ * fderiv ℝ φ z I) / 2 * I_sq

/-- `∫ ∂̄φ(z)/(z - w) = -π φ(w)`. -/
theorem pompeiu (w : ℂ) : ∫ z, dbar φ z / (z - w) = -Real.pi * φ w := by
  obtain ⟨R, hR, hb⟩ := bound hφ hc
  have cf := cont_fderiv hφ
  have cd := dir_cont
  let g₁ := fun p : ℝ × ℝ => fderiv ℝ φ (w + p.1 * dir p.2) (dir p.2)
  let g₂ := fun p : ℝ × ℝ => fderiv ℝ φ (w + p.1 * dir p.2) (I * dir p.2)
  have c₁ : Continuous g₁ := by simp only [g₁]; fun_prop
  have c₂ : Continuous g₂ := by simp only [g₂]; fun_prop
  let S : ℝ := R + ‖w‖
  have hS : 0 < S := by positivity
  have far {r τ : ℝ} (hr : S ≤ r) : R ≤ ‖w + r * dir τ‖ := by
    have h1 : ‖(r:ℂ) * dir τ‖ = r := by
      rw [norm_mul, dir_norm, mul_one, norm_real, Real.norm_of_nonneg (hS.le.trans hr)]
    have := norm_sub_le (w + r * dir τ) w
    rw [add_sub_cancel_left, h1] at this
    simp only [S] at hr; linarith
  have int_ {g : ℝ × ℝ → ℂ} (cg : Continuous g) (h0 : ∀ p : ℝ × ℝ, S ≤ p.1 → g p = 0) :
      IntegrableOn g (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 S ×ˢ Icc (-Real.pi) Real.pi)
      (cg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, τ⟩ ⟨⟨h1, h2⟩, h3⟩
    refine h0 _ ?_
    by_contra! hl
    exact h3 ⟨⟨(mem_Ioi.1 h1).le, hl.le⟩, Ioo_subset_Icc_self h2⟩
  have i₁ := int_ c₁ fun p hp => by simp only [g₁]; rw [(hb _ (far hp)).2]; rfl
  have i₂ := int_ c₂ fun p hp => by simp only [g₂]; rw [(hb _ (far hp)).2]; rfl
  have ray (r τ : ℝ) : HasDerivAt (fun r : ℝ => w + r * dir τ) (dir τ) r := by
    simpa using ((hasDerivAt_id r).ofReal_comp.mul_const (dir τ)).const_add w
  have arc_ (r τ : ℝ) : HasDerivAt (fun τ : ℝ => w + r * dir τ) (r * (I * dir τ)) τ :=
    ((dir_deriv τ).const_mul (r:ℂ)).const_add w
  have dφ (z : ℂ) : HasFDerivAt φ (fderiv ℝ φ z) z := (hφ.differentiable one_ne_zero z).hasFDerivAt
  -- the first term
  have I₁ : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g₁ p = -(2 * Real.pi) * φ w := by
    have inner (τ : ℝ) : ∫ r in Ioi (0:ℝ), g₁ (r, τ) = - φ w := by
      have d (r : ℝ) : HasDerivAt (fun r : ℝ => φ (w + r * dir τ)) (g₁ (r, τ)) r :=
        (dφ _).comp_hasDerivAt r (ray r τ)
      have ii : IntegrableOn (fun r => g₁ (r, τ)) (Ioi 0) := by
        refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 S)
          ((by fun_prop : Continuous fun r => g₁ (r, τ)).continuousOn.integrableOn_compact
            isCompact_Icc) measurableSet_Ioi ?_
        rintro r ⟨h1, h3⟩
        have : S ≤ r := by by_contra! hl; exact h3 ⟨(mem_Ioi.1 h1).le, hl.le⟩
        simp only [g₁]; rw [(hb _ (far this)).2]; rfl
      have := integral_Ioi_of_hasDerivAt_of_tendsto (d 0).continuousAt.continuousWithinAt
        (fun r _ => d r) ii (m := 0) (tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop S] with r hr using ((hb _ (far hr)).1).symm))
      simpa using this
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ (by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact i₁)]
    simp only [inner]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    simp only [real_smul]; push_cast; ring
  -- the second term
  have I₂ : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g₂ p = 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ (by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact i₂)]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℂ)), integral_zero]
    intro r hr
    have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.1 hr).ne'
    have d (τ : ℝ) : HasDerivAt (fun τ : ℝ => φ (w + r * dir τ)) (r * g₂ (r, τ)) τ := by
      refine ((dφ _).comp_hasDerivAt τ (arc_ r τ)).congr_deriv ?_
      have := (fderiv ℝ φ (w + r * dir τ)).map_smul r (I * dir τ)
      rwa [real_smul, real_smul] at this
    have c : Continuous fun τ => (r:ℂ) * g₂ (r, τ) := by fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
      (fun τ _ => d τ) (c.intervalIntegrable _ _)
    rw [show dir Real.pi = dir (-Real.pi) by simp [dir], sub_self,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at this
    exact (mul_eq_zero.1 this).resolve_left hr0
  -- polar coordinates
  rw [← integral_add_left_eq_self _ w, ← Complex.integral_comp_polarCoord_symm]
  have e : ∀ p ∈ polarCoord.target, p.1 • (dbar φ (w + Complex.polarCoord.symm p) /
      (w + Complex.polarCoord.symm p - w)) = (1/2 : ℂ) * g₁ p + (I/2) * g₂ p := by
    rintro ⟨r, τ⟩ hp
    have hr : (r:ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.1 hp.1).ne'
    rw [Complex.polarCoord_symm_apply]
    change r • (dbar φ (w + r * dir τ) / (w + r * dir τ - w)) = _
    have hd := dir_ne τ
    rw [add_sub_cancel_left, real_smul, ← mul_div_assoc, mul_div_mul_left _ _ hr, dbar_polar]
    simp only [g₁, g₂]; ring
  have mt : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  rw [setIntegral_congr_fun mt e, polarCoord_target,
    integral_add (i₁.const_mul _) (i₂.const_mul _), integral_const_mul, integral_const_mul, I₁, I₂]
  ring

end Pompeiu

/-- The function `1/|u|` on a disc is integrable over the plane. -/
lemma kernel (ρ : ℝ) : Integrable (fun u : ℂ => (Iic ρ).indicator (fun r : ℝ => r⁻¹) ‖u‖) := by
  refine (integrable_fun_norm_addHaar (μ := (volume : Measure ℂ))
    (f := (Iic ρ).indicator fun r : ℝ => r⁻¹)).2 ?_
  rw [Complex.finrank_real_complex]
  refine IntegrableOn.congr_fun (f := (Iic ρ).indicator fun _ => (1:ℝ)) ?_ ?_ measurableSet_Ioi
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact integrableOn_const (by simp)
  · intro r hr
    have : r ≠ 0 := (mem_Ioi.1 hr).ne'
    by_cases h : r ∈ Iic ρ
    · simp [indicator_of_mem h, this]
    · simp [indicator_of_notMem h]

/-- A curve has measure zero. -/
lemma null {x v : ℝ → ℂ} {P : ℝ} (h : Curve x v P) : volume (range x) = 0 := by
  have e : range x = (fun z : ℂ => x z.re) '' univ := by
    ext w; constructor
    · rintro ⟨t, rfl⟩; exact ⟨(t:ℂ), trivial, by simp⟩
    · rintro ⟨z, -, rfl⟩; exact ⟨z.re, rfl⟩
  rw [e]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun z : ℂ => (ContinuousLinearMap.toSpanSingleton ℝ (v z.re)).comp reCLM)
    (fun z _ => ((h.deriv z.re).hasFDerivAt.comp z reCLM.hasFDerivAt).hasFDerivWithinAt) ?_
  intro z _
  by_contra hd
  have inj := LinearMap.ker_eq_bot'.1
    ((LinearMap.equivOfDetNeZero _ hd).ker) I (by
      simp [LinearMap.equivOfDetNeZero])
  exact I_ne_zero inj

/-- Step 3. -/
theorem formula {x v : ℝ → ℂ} {P : ℝ} (h : Curve x v P) {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    ∫ t in (0:ℝ)..P, φ (x t) * v t = 2 * I * ∫ z, dbar φ z * wind x v P z := by
  have hP := h.pos.le
  obtain ⟨R, hR, hb⟩ := bound hφ hc
  have cd := cont_dbar hφ
  have cx := h.cx
  have cv := h.cont
  have d0 {z : ℂ} (hz : R ≤ ‖z‖) : dbar φ z = 0 := by rw [dbar, (hb z hz).2]; simp
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn cd.continuousOn
  obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0:ℝ)) (b := P)).exists_bound_of_continuousOn cv.continuousOn
  obtain ⟨X, hX⟩ := h.compact.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp [hR.le]))
  let H := fun u : ℂ => (Iic (R + X)).indicator (fun r : ℝ => r⁻¹) ‖u‖
  have iH : Integrable H := kernel _
  let k := fun (t : ℝ) (z : ℂ) => dbar φ z * (v t / (x t - z))
  have bd (t) (ht : t ∈ Icc 0 P) (z : ℂ) : ‖k t z‖ ≤ C * V * H (z - x t) := by
    have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV t ht)
    rcases le_or_gt R ‖z‖ with hz | hz
    · simp only [k, d0 hz, zero_mul, norm_zero]
      refine mul_nonneg (mul_nonneg hC0 hV0) ?_
      simp only [H, indicator_apply]
      split_ifs
      · exact inv_nonneg.2 (norm_nonneg _)
      · exact le_rfl
    · have h1 : ‖z - x t‖ ∈ Iic (R + X) :=
        (norm_sub_le _ _).trans (add_le_add hz.le (hX _ (mem_range_self t)))
      simp only [k, H, indicator_of_mem h1, norm_mul, norm_div]
      rw [norm_sub_rev (x t) z, mul_assoc, div_eq_mul_inv]
      gcongr
      · exact hC z (by simpa using hz.le)
      · exact hV t ht
  have mk : Measurable (Function.uncurry k) := by
    simp only [k, Function.uncurry_def]
    exact (cd.measurable.comp measurable_snd).mul ((cv.measurable.comp measurable_fst).div
      ((cx.measurable.comp measurable_fst).sub measurable_snd))
  have ae : ∀ᵐ t ∂(volume.restrict (Ioc 0 P)), t ∈ Icc 0 P :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Ioc_subset_Icc_self ht
  have it (t : ℝ) : Integrable fun z => C * V * H (z - x t) := (iH.comp_sub_right (x t)).const_mul _
  have ik : Integrable (Function.uncurry k) ((volume.restrict (Ioc 0 P)).prod volume) := by
    refine (integrable_prod_iff mk.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae] with t ht
      exact (it t).mono' (mk.of_uncurry_left (x := t)).aestronglyMeasurable
        (Eventually.of_forall (bd t ht))
    · refine Integrable.mono' (g := fun _ => C * V * ∫ u, H u) (integrable_const _)
        mk.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [ae] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul,
        ← integral_sub_right_eq_self (fun u => C * V * H u) (x t)]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (it t)
        (Eventually.of_forall (bd t ht))
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have inner (t : ℝ) : φ (x t) * v t = (Real.pi : ℂ)⁻¹ * ∫ z, k t z := by
    have p := pompeiu hφ hc (x t)
    have : ∫ z, k t z = (-v t) * ∫ z, dbar φ z / (z - x t) := by
      rw [← integral_const_mul]
      congr 1; ext z
      simp only [k]
      rw [← neg_sub z (x t), div_neg]; ring
    rw [this, p]; field_simp
  calc ∫ t in (0:ℝ)..P, φ (x t) * v t
      = (Real.pi : ℂ)⁻¹ * ∫ t in Ioc 0 P, ∫ z, k t z := by
        rw [intervalIntegral.integral_of_le hP, ← integral_const_mul]
        simp only [inner]
    _ = (Real.pi : ℂ)⁻¹ * ∫ z, ∫ t in Ioc 0 P, k t z := by rw [integral_integral_swap ik]
    _ = _ := by
        rw [← integral_const_mul, ← integral_const_mul]
        congr 1; ext z
        simp only [k]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hP]
        change _ * (_ * arcInt x v 0 P z) = _
        rw [wind]
        have := I_ne_zero
        field_simp

end Arche.Lessons.PlaneFlows.Flux
