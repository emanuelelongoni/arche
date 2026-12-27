import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Polar
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

def radius (z : ℝ × ℝ) := √(z.1^2 + z.2^2)

def point (r t : ℝ) := (r * cos t, r * sin t)

/-- The product of the uniform laws on [0,1] and (-π,π). -/
def draws : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0:ℝ) 1)).prod
    (ENNReal.ofReal (1/(2*π)) • volume.restrict (Ioo (-π) π))

theorem draws_probability : IsProbabilityMeasure draws := by
  constructor
  rw [draws, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc,
    smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul,
    sub_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [show 1/(2*π) * (π - -π) = 1 by have := pi_pos.ne'; field_simp; ring, ENNReal.ofReal_one]

def disc : Set (ℝ × ℝ) := {z | radius z ≤ 1}

private lemma radial (r t : ℝ) (hr : 0 < r) : radius (point r t) = r := by
  change √((r*cos t)^2 + (r*sin t)^2) = r
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr.le]

private lemma push (R w d : ℝ → ℝ) (hm : Measurable R) (hw : Measurable w)
    (changeVar : ∀ h : ℝ → ℝ≥0∞,
      (∫⁻ u in Ioc (0:ℝ) 1, h (R u)) = ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (w r) * h r)
    (jac : ∀ r, 0 < r → r * d r = w r * (1/(2*π))) :
    draws.map (fun p => point (R p.1) p.2) =
      (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (d (radius z))) := by
  have hdisc : MeasurableSet disc := measurableSet_le (by unfold radius; fun_prop) measurable_const
  ext S hS
  let H := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hH : Measurable H := measurable_const.indicator hS
  let c := ENNReal.ofReal (1/(2*π))
  let F := fun r => ∫⁻ t in Ioo (-π) π, H (point r t)
  let G := fun p : ℝ × ℝ => ENNReal.ofReal (w p.1) * (c * H (point p.1 p.2))
  let P := fun p : ℝ × ℝ => point (R p.1) p.2
  have hp : Measurable P := by unfold P point; fun_prop
  have hg : Measurable G := by unfold G point; fun_prop
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  change draws.map P S = _
  calc
    _ = ∫⁻ z, H z ∂draws.map P := (lintegral_indicator_one hS).symm
    _ = ∫⁻ u in Ioc (0:ℝ) 1, c * F (R u) := by
      rw [lintegral_map hH hp, draws, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        lintegral_prod (fun p => H (P p)) (hH.comp hp).aemeasurable]
      simp only [P, F, c, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (w r) * (c * F r) := changeVar (fun r => c * F r)
    _ = ∫⁻ p in Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π, G p := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod G hg.aemeasurable]
      simp only [G, F, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hc]
    _ = ∫⁻ p in polarCoord.target, (Iic (1:ℝ) ×ˢ (univ : Set ℝ)).indicator G p := by
      rw [lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ),
        Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ), polarCoord_target]
      congr 2
      ext p
      simp [and_assoc, and_comm]
    _ = _ := by
      rw [withDensity_apply _ hS, Measure.restrict_restrict hS,
        ← lintegral_indicator (hS.inter hdisc), ← lintegral_comp_polarCoord_symm]
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      rintro ⟨r,t⟩ hrt
      dsimp only
      have hr : 0 < r := hrt.1
      have hrad : radius (polarCoord.symm (r,t)) = r := radial r t hr
      by_cases h : r ≤ 1
      · by_cases hs : point r t ∈ S
        · have hmem : polarCoord.symm (r,t) ∈ S ∩ disc :=
            ⟨hs, show radius (polarCoord.symm (r,t)) ≤ 1 by rwa [hrad]⟩
          rw [indicator_of_mem (show (r,t) ∈ Iic (1:ℝ) ×ˢ univ from ⟨h,trivial⟩),
            indicator_of_mem hmem, hrad, smul_eq_mul]
          simp only [G,H,indicator_of_mem hs,mul_one,c]
          rw [← ENNReal.ofReal_mul hr.le, jac r hr, mul_comm (w r),
            ENNReal.ofReal_mul (by positivity), mul_comm]
        · rw [indicator_of_notMem (show polarCoord.symm (r,t) ∉ S ∩ disc from fun e => hs e.1)]
          simp [G,H,hs]
      · have hnot : polarCoord.symm (r,t) ∉ S ∩ disc :=
          fun e => h (hrad ▸ (show radius (polarCoord.symm (r,t)) ≤ 1 from e.2))
        rw [indicator_of_notMem hnot, indicator_of_notMem (show (r,t) ∉ Iic (1:ℝ) ×ˢ univ
          from fun e => h e.1), smul_zero]

private lemma sqrt_subst (h : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioc (0:ℝ) 1, h (√u)) = ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (2*r) * h r := by
  have him : (fun r : ℝ => r^2) '' Ioc 0 1 = Ioc 0 1 := by
    ext y
    constructor
    · rintro ⟨x,⟨h1,h2⟩,rfl⟩
      exact ⟨sq_pos_of_pos h1, pow_le_one₀ h1.le h2⟩
    · intro hy
      exact ⟨√y, ⟨sqrt_pos.2 hy.1,sqrt_le_one.2 hy.2⟩,sq_sqrt hy.1.le⟩
  have hd (r : ℝ) (_ : r ∈ Ioc (0:ℝ) 1) :
      HasDerivWithinAt (fun x => x^2) (2*r) (Ioc 0 1) r := by
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioc 0 1)
  have hmono : MonotoneOn (fun r : ℝ => r^2) (Ioc 0 1) :=
    fun _ hx _ _ hxy => pow_le_pow_left₀ hx.1.le hxy _
  have hs := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc hd hmono
    (fun u => h (√u))
  rw [him] at hs
  refine hs.trans (setLIntegral_congr_fun measurableSet_Ioc ?_)
  intro x hx
  simp only [sqrt_sq hx.1.le]

theorem m1 :
    draws.map (fun p => point p.1 p.2) =
      (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (1/(2*π*radius z))) ∧
    draws.map (fun p => point (√p.1) p.2) =
      (volume.restrict disc).withDensity (fun _ => ENNReal.ofReal (1/π)) := by
  constructor
  · apply push id (fun _ => 1) (fun r => 1/(2*π*r)) measurable_id measurable_const
    · intro h; simp
    · intro r hr; field_simp
  · apply push Real.sqrt (fun r => 2*r) (fun _ => 1/π) (by fun_prop) (by fun_prop) sqrt_subst
    intro r hr
    field_simp

end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Polar
