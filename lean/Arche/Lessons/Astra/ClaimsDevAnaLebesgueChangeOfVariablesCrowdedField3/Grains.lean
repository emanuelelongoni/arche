import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField3.Grains
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

-- Polar pushforward argument adapted from CrowdedField1.Polar for a general radial law.
def radius (z : ℝ × ℝ) := √(z.1^2 + z.2^2)

def polarPoint (r t : ℝ) := (r * cos t, r * sin t)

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

private lemma radial (r t : ℝ) (hr : 0 < r) : radius (polarPoint r t) = r := by
  change √((r*cos t)^2 + (r*sin t)^2) = r
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr.le]

private lemma push (R w d : ℝ → ℝ) (hm : Measurable R) (hw : Measurable w)
    (changeVar : ∀ h : ℝ → ℝ≥0∞,
      (∫⁻ u in Ioc (0:ℝ) 1, h (R u)) = ∫⁻ r in Ioc (0:ℝ) 1, ENNReal.ofReal (w r) * h r)
    (jac : ∀ r, 0 < r → r * d r = w r * (1/(2*π))) :
    draws.map (fun p => polarPoint (R p.1) p.2) =
      (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (d (radius z))) := by
  have hdisc : MeasurableSet disc := measurableSet_le (by unfold radius; fun_prop) measurable_const
  ext S hS
  let H := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hH : Measurable H := measurable_const.indicator hS
  let c := ENNReal.ofReal (1/(2*π))
  let F := fun r => ∫⁻ t in Ioo (-π) π, H (polarPoint r t)
  let G := fun p : ℝ × ℝ => ENNReal.ofReal (w p.1) * (c * H (polarPoint p.1 p.2))
  let P := fun p : ℝ × ℝ => polarPoint (R p.1) p.2
  have hp : Measurable P := by unfold P polarPoint; fun_prop
  have hg : Measurable G := by unfold G polarPoint; fun_prop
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
      · by_cases hs : polarPoint r t ∈ S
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

def point (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ c * Real.cos p.2, p.1 ^ c * Real.sin p.2)

def law (c : ℝ) := Measure.map (point c) ((ENNReal.ofReal (2 * Real.pi))⁻¹ •
  (volume.restrict (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) : Measure (ℝ × ℝ)))

lemma rad (c : ℝ) (p : ℝ × ℝ) (hp : 0 ≤ p.1) : radius (point c p) = p.1 ^ c := by
  simp only [radius, point, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq (Real.rpow_nonneg hp c)]

theorem cdf (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    law c {p | radius p ≤ r} = ENNReal.ofReal (r ^ (1 / c)) := by
  have mp : Measurable (point c) := by unfold point; fun_prop
  have me : MeasurableSet {p | radius p ≤ r} :=
    measurableSet_le (by unfold radius; fun_prop) measurable_const
  rw [law, Measure.map_apply mp me, smul_apply, Measure.restrict_apply (me.preimage mp),
    smul_eq_mul, one_div]
  let t := r ^ c⁻¹
  have lt : t ≤ 1 := Real.rpow_le_one hr.1 hr.2 (by positivity)
  have eq : point c ⁻¹' {p | radius p ≤ r} ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (-π) π) =
      (Ioc 0 t ∩ Ioo 0 1) ×ˢ Ioo (-π) π := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioo, mem_Ioc]
    by_cases h : 0 < p.1
    · rw [rad c p h.le, ← Real.le_rpow_inv_iff_of_pos h.le hr.1 hc]
      unfold t
      tauto
    · simp [h]
  have len : volume (Ioc 0 t ∩ Ioo 0 1) = ENNReal.ofReal t := by
    apply le_antisymm
    · simpa using (measure_mono (μ := volume) (inter_subset_left :
        Ioc 0 t ∩ Ioo 0 1 ⊆ Ioc 0 t))
    · have sub : Ioo 0 t ⊆ Ioc 0 t ∩ Ioo 0 1 :=
        fun _ h => ⟨⟨h.1, h.2.le⟩, h.1, h.2.trans_le lt⟩
      simpa using measure_mono (μ := volume) sub
  rw [eq, Measure.volume_eq_prod, Measure.prod_prod, len, Real.volume_Ioo,
    show π - -π = 2 * π by ring, mul_comm (ENNReal.ofReal t), ← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]



open Filter Topology

noncomputable def density (c r : ℝ) : ℝ := r ^ (1 / c - 2) / (2 * Real.pi * c)

theorem profile (c : ℝ) (hc : 0 < c) :
    (Set.EqOn (density c) (fun _ => 1 / Real.pi) (Set.Ioc 0 1) ↔ c = 1/2) ∧
    ((∃ k, Set.EqOn (density c) (fun _ => k) (Set.Ioc 0 1)) ↔ c = 1/2) ∧
    (1/2 < c → Tendsto (density c) (𝓝[>] 0) atTop) ∧
    (c < 1/2 → Tendsto (density c) (𝓝[>] 0) (𝓝 0)) := by
  have pos (h : c < 1/2) : 0 < 1/c - 2 :=
    sub_pos.mpr ((lt_one_div (by norm_num) hc).mpr h)
  have neg (h : 1/2 < c) : 1/c - 2 < 0 :=
    sub_neg.mpr ((one_div_lt hc (by norm_num)).mpr h)
  have flat (h : c = 1/2) : Set.EqOn (density c) (fun _ => 1 / Real.pi) (Set.Ioc 0 1) := by
    intro r _
    rw [density, h]
    norm_num
    ring_nf
  have only (k : ℝ) (h : Set.EqOn (density c) (fun _ => k) (Set.Ioc 0 1)) : c = 1/2 := by
    have e := (h (show (1/2 : ℝ) ∈ Set.Ioc 0 1 by constructor <;> norm_num)).trans
      (h (show (1 : ℝ) ∈ Set.Ioc 0 1 by constructor <;> norm_num)).symm
    rw [density, density, Real.one_rpow, div_left_inj₀ (by positivity)] at e
    rcases lt_trichotomy c (1/2) with hl|he|hg
    · exact (ne_of_lt (Real.rpow_lt_one (by norm_num) (by norm_num) (pos hl)) e).elim
    · exact he
    · exact (ne_of_gt (Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num) (by norm_num)
        (neg hg)) e).elim
  refine ⟨⟨only _,flat⟩, ⟨fun ⟨k,h⟩ => only k h, fun h => ⟨_,flat h⟩⟩, ?_, ?_⟩
  · intro h
    exact (tendsto_rpow_neg_nhdsGT_zero (neg h)).atTop_div_const (by positivity)
  · intro h
    have limit : ContinuousAt (density c) 0 := by
      unfold density
      have := pos h
      fun_prop (disch := positivity)
    simpa only [density, Real.zero_rpow (pos h).ne', zero_div] using
      (limit.continuousWithinAt : ContinuousWithinAt (density c) (Set.Ioi 0) 0).tendsto


lemma transformed (b : ℝ) (hb : 0 < b) :
    law b = (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (density b (radius z))) := by
  have hd : (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      (volume.restrict (Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) : Measure (ℝ × ℝ)) = draws := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Icc,
      draws, Measure.prod_smul_right, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [law, hd]
  apply push (fun r => r ^ b) (fun r => b⁻¹ * r ^ (b⁻¹ - 1)) (density b)
    (by fun_prop) (by fun_prop)
  · intro h
    have him : (fun r : ℝ => r^b⁻¹) '' Ioc 0 1 = Ioc 0 1 := by
      ext y
      constructor
      · rintro ⟨x,⟨h1,h2⟩,rfl⟩
        exact ⟨rpow_pos_of_pos h1 _, rpow_le_one h1.le h2 (by positivity)⟩
      · intro hy
        exact ⟨y^b, ⟨rpow_pos_of_pos hy.1 _, rpow_le_one hy.1.le hy.2 hb.le⟩,
          rpow_rpow_inv hy.1.le hb.ne'⟩
    have deriv (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :
        HasDerivWithinAt (fun x => x^b⁻¹) (b⁻¹ * r ^ (b⁻¹ - 1)) (Ioc 0 1) r :=
      (hasDerivAt_rpow_const (Or.inl hr.1.ne')).hasDerivWithinAt
    have mono : MonotoneOn (fun r : ℝ => r^b⁻¹) (Ioc 0 1) :=
      fun _ hx _ _ hxy => rpow_le_rpow hx.1.le hxy (by positivity)
    have hs := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc deriv mono
      (fun u => h (u ^ b))
    rw [him] at hs
    refine hs.trans (setLIntegral_congr_fun measurableSet_Ioc ?_)
    intro x hx
    simp only [rpow_inv_rpow hx.1.le hb.ne']
  · intro r hr
    unfold density
    rw [one_div, show b⁻¹ - 1 = b⁻¹ - 2 + 1 by ring, rpow_add_one hr.ne']
    field_simp

theorem certificate (c : ℝ) (hc : 0 < c) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, law c {p | radius p ≤ r} = ENNReal.ofReal (r ^ (1 / c))) ∧
    law c = (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (density c (radius z))) ∧
    (Set.EqOn (density c) (fun _ => 1 / Real.pi) (Set.Ioc 0 1) ↔ c = 1/2) ∧
    ((∃ k, Set.EqOn (density c) (fun _ => k) (Set.Ioc 0 1)) ↔ c = 1/2) ∧
    (1/2 < c → Tendsto (density c) (𝓝[>] 0) atTop) ∧
    (c < 1/2 → Tendsto (density c) (𝓝[>] 0) (𝓝 0)) :=
  ⟨cdf c hc, transformed c hc, profile c hc⟩

end

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField3.Grains
