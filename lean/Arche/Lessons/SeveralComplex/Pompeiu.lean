import Mathlib

/-! Step 1 of ana.several-complex.dbar.proof: a smooth function of one complex variable with
compact support is recovered from its derivative with respect to the conjugate variable. -/

namespace Arche.Lessons.SeveralComplex.Pompeiu
noncomputable section
open MeasureTheory Complex Set Metric Function
open scoped Real

/-- The derivative with respect to the conjugate variable, ½(∂h/∂x + i ∂h/∂y). -/
def dbar (h : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ h z 1 + I * fderiv ℝ h z I) / 2

def polar (p : ℝ × ℝ) : ℂ := p.1 * exp (p.2 * I)

lemma polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = polar p := by
  rw [Complex.polarCoord_symm_apply, polar, exp_mul_I]; simp

@[fun_prop] lemma continuous_polar : Continuous polar := by unfold polar; fun_prop

lemma norm_polar (p : ℝ × ℝ) : ‖polar p‖ = |p.1| := by simp [polar, norm_exp_ofReal_mul_I]

abbrev strip : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-π) π

lemma integral_polar (f : ℂ → ℂ) : ∫ ζ, f ζ = ∫ p in strip, (p.1 : ℂ) * f (polar p) := by
  rw [← Complex.integral_comp_polarCoord_symm]
  simp only [polar_eq, real_smul]
  rfl

/-- 1/|ζ| is integrable on discs. -/
lemma kernel_integrable (R : ℝ) : IntegrableOn (fun ζ : ℂ => ζ⁻¹) (closedBall 0 R) := by
  refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_closedBall,
    ← Complex.lintegral_comp_polarCoord_symm]
  refine lt_of_le_of_lt (b := ∫⁻ p in strip, (Iic R ×ˢ univ).indicator 1 p) ?_ ?_
  · refine setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have h0 : 0 < p.1 := hp.1
    rw [polar_eq]
    by_cases h : p.1 ≤ R
    · rw [indicator_of_mem (by simpa [norm_polar, abs_of_pos h0] using h),
        indicator_of_mem (by simpa using h), smul_eq_mul, Pi.one_apply, eNorm_inv (by
          rw [← norm_pos_iff, norm_polar]; positivity), ← ofReal_norm, norm_polar,
        abs_of_pos h0]
      exact ENNReal.mul_inv_le_one _
    · rw [indicator_of_notMem (by simpa [norm_polar, abs_of_pos h0] using h)]
      simp
  · rw [lintegral_indicator_one (measurableSet_Iic.prod MeasurableSet.univ),
      Measure.restrict_apply (measurableSet_Iic.prod MeasurableSet.univ), prod_inter_prod,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp only [univ_inter, Iic_inter_Ioi, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma kernel_local : LocallyIntegrable (fun ζ : ℂ => ζ⁻¹) := fun z =>
  ⟨closedBall 0 (‖z‖ + 1), closedBall_mem_nhds_of_mem (by simp) , kernel_integrable _⟩

/-- A continuous function on the strip that is 0 for large radii is integrable. -/
lemma strip_integrable {f : ℝ × ℝ → ℂ} (hf : Continuous f) {R : ℝ}
    (h0 : ∀ p, R < p.1 → f p = 0) : IntegrableOn f strip := by
  have K : IntegrableOn f (Icc 0 R ×ˢ Icc (-π) π) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine K.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
  rintro p ⟨⟨h1, h2⟩, h3⟩
  apply h0
  by_contra h
  exact h3 ⟨⟨(mem_Ioi.mp h1).le, not_lt.mp h⟩, Ioo_subset_Icc_self h2⟩

variable {H : ℂ → ℂ}

/-- The derivative in polar coordinates. -/
lemma dbar_polar (z : ℂ) (θ : ℝ) :
    exp (-(θ * I)) * dbar H z =
      (fderiv ℝ H z (exp (θ * I)) + I * fderiv ℝ H z (I * exp (θ * I))) / 2 := by
  have e : exp (θ * I) = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by
    rw [exp_mul_I]; simp
  have e' : I * exp (θ * I) = -Real.sin θ • (1 : ℂ) + Real.cos θ • I := by
    rw [exp_mul_I]; simp only [real_smul, ofReal_neg, ofReal_cos, ofReal_sin]
    linear_combination (Complex.sin θ) * I_sq
  rw [e', e]
  simp only [map_add, map_smul, dbar]
  simp only [real_smul, ← neg_mul, exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ofReal_neg, ofReal_cos, ofReal_sin]
  linear_combination (-(Complex.sin θ) * fderiv ℝ H z I / 2) * I_sq

lemma hasDerivAt_radius (hH : ContDiff ℝ 1 H) (ρ θ : ℝ) :
    HasDerivAt (fun ρ : ℝ => H (polar (ρ, θ))) (fderiv ℝ H (polar (ρ, θ)) (exp (θ * I))) ρ := by
  have h : HasDerivAt (fun ρ : ℝ => polar (ρ, θ)) (exp (θ * I)) ρ := by
    simpa [polar] using (hasDerivAt_id ρ).ofReal_comp.mul_const (exp (θ * I))
  exact ((hH.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt ρ h

lemma hasDerivAt_angle (hH : ContDiff ℝ 1 H) (ρ θ : ℝ) :
    HasDerivAt (fun θ : ℝ => H (polar (ρ, θ)))
      (ρ * fderiv ℝ H (polar (ρ, θ)) (I * exp (θ * I))) θ := by
  have h : HasDerivAt (fun θ : ℝ => polar (ρ, θ)) (ρ • (I * exp (θ * I))) θ := by
    have := (((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp).const_mul (ρ : ℂ)
    simpa [polar, mul_comm] using this
  have k := ((hH.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ h
  rwa [map_smul, real_smul] at k

/-- The integral of (1/ζ) ∂H/∂ζ̄ is -πH(0). -/
lemma integral_dbar (hH : ContDiff ℝ 1 H) (hc : HasCompactSupport H) :
    ∫ ζ, ζ⁻¹ * dbar H ζ = -π * H 0 := by
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport H) from hc).isBounded.exists_norm_le
  have cD : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have far (p : ℝ × ℝ) (hp : R < p.1) : fderiv ℝ H (polar p) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR _ (tsupport_fderiv_subset ℝ hm)
    rw [norm_polar] at this
    exact absurd (hp.trans_le ((le_abs_self _).trans this)) (lt_irrefl _)
  let A := fun p : ℝ × ℝ => fderiv ℝ H (polar p) (exp (p.2 * I))
  let B := fun p : ℝ × ℝ => fderiv ℝ H (polar p) (I * exp (p.2 * I))
  have cA : Continuous A := (cD.comp continuous_polar).clm_apply (by fun_prop)
  have cB : Continuous B := (cD.comp continuous_polar).clm_apply (by fun_prop)
  have iA : IntegrableOn A strip := strip_integrable (R := R) cA fun p hp => by simp [A, far p hp]
  have iB : IntegrableOn B strip := strip_integrable (R := R) cB fun p hp => by simp [B, far p hp]
  -- the first term, integrated over the radius
  have first : ∫ p in strip, A p = -(2 * π) * H 0 := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ (by
      exact iA.swap)]
    have radial (θ : ℝ) : ∫ ρ in Ioi (0:ℝ), A (ρ, θ) = - H 0 := by
      have h : Filter.Tendsto (fun ρ : ℝ => H (polar (ρ, θ))) Filter.atTop (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop R] with ρ hρ
        symm
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        have := hR _ hm
        rw [norm_polar] at this
        exact absurd (hρ.trans_le ((le_abs_self _).trans this)) (lt_irrefl _)
      have i : IntegrableOn (fun ρ : ℝ => A (ρ, θ)) (Ioi 0) := by
        have c : Continuous fun ρ : ℝ => A (ρ, θ) := by fun_prop
        refine (c.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := R)))
          |>.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
        rintro ρ ⟨h1, h3⟩
        have : R < ρ := by
          by_contra h; exact h3 ⟨(mem_Ioi.mp h1).le, not_lt.mp h⟩
        simp [A, far (ρ, θ) this]
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun ρ _ => hasDerivAt_radius hH ρ θ) i h]
      simp [polar]
    simp only [Prod.swap_prod_mk, radial]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]), real_smul]
    push_cast
    ring
  -- the second term, integrated over the angle
  have second : ∫ p in strip, B p = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ iB]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => ?_
    have ne : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp hρ).ne'
    have c : Continuous fun θ : ℝ => (ρ : ℂ) * B (ρ, θ) := by fun_prop
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_angle hH ρ θ) (c.intervalIntegrable (-π) π)
    have per : polar (ρ, π) = polar (ρ, -π) := by
      simp [polar, exp_neg, exp_pi_mul_I]
    rw [per, sub_self, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at F
    exact (mul_eq_zero.mp F).resolve_left ne
  have split : ∀ p ∈ strip, (p.1 : ℂ) * ((polar p)⁻¹ * dbar H (polar p)) =
      (A p + I * B p) / 2 := by
    intro p hp
    have ne : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp hp.1).ne'
    rw [← dbar_polar, polar, mul_inv, ← exp_neg]
    field_simp
  rw [integral_polar, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) split,
    integral_div, integral_add iA (iB.const_mul I), integral_const_mul, first, second]
  ring

/-- ana.several-complex.dbar.proof, step 1. -/
theorem pompeiu {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (z : ℂ) :
    h z = (π : ℂ)⁻¹ * ∫ ζ, ζ⁻¹ * dbar h (z - ζ) := by
  let H := fun ζ => h (z - ζ)
  have hH : ContDiff ℝ 1 H := hh.comp (contDiff_const.sub contDiff_id)
  have cH : HasCompactSupport H := hc.comp_homeomorph (Homeomorph.subLeft z)
  have d (ζ : ℂ) : dbar H ζ = -dbar h (z - ζ) := by
    have k : HasFDerivAt H (-(fderiv ℝ h (z - ζ))) ζ := by
      have := ((hh.differentiable one_ne_zero (z - ζ)).hasFDerivAt).comp ζ
        ((hasFDerivAt_id (𝕜 := ℝ) ζ).const_sub z)
      have e : -(fderiv ℝ h (z - ζ)) =
          (fderiv ℝ h (z - ζ)).comp (-ContinuousLinearMap.id ℝ ℂ) := by ext; simp
      rw [e]; exact this
    simp only [dbar, k.fderiv, neg_apply]
    ring
  have K := integral_dbar hH cH
  simp only [d, mul_neg, integral_neg, H, sub_zero] at K
  have ne : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ ne]
  linear_combination K

end
end Arche.Lessons.SeveralComplex.Pompeiu
