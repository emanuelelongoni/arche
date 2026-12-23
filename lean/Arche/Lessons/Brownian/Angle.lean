import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Step 2 of `prob.brownian.arcsine.proof`: the angle of a pair of independent standard normal
variables is uniformly distributed. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Angle

/-- The distribution of `(X, Y)` with independent standard normal `X, Y`. -/
noncomputable abbrev plane : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The density of `(X, Y)` in polar coordinates: it depends only on `r`. -/
noncomputable def radial (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * Real.exp (-r ^ 2 / 2))

theorem density_radial (r θ : ℝ) :
    gaussianPDF 0 1 (r * Real.cos θ) * gaussianPDF 0 1 (r * Real.sin θ) = radial r := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), radial]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  linear_combination (-(r ^ 2) / 2) * Real.sin_sq_add_cos_sq θ

/-- The probability of a cone is a constant times the measure of its angles. -/
theorem cone_aux {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {Θ : Set ℝ} (hΘ : MeasurableSet Θ)
    (h : ∀ r θ, 0 < r → ((r * Real.cos θ, r * Real.sin θ) ∈ S ↔ θ ∈ Θ)) :
    plane S = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * radial r) *
      volume (Θ ∩ Ioo (-Real.pi) Real.pi) := by
  have mr : Measurable fun r => ENNReal.ofReal r * radial r := by unfold radial; fun_prop
  have e1 : plane = volume.withDensity fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 := by
    rw [plane, gaussianReal_of_var_ne_zero _ one_ne_zero,
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
    rfl
  rw [e1, withDensity_apply _ hS, ← lintegral_indicator hS, ← lintegral_comp_polarCoord_symm]
  have e2 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • S.indicator
      (fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) (polarCoord.symm p) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (ENNReal.ofReal p.1 * radial p.1) * Θ.indicator 1 p.2 := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have h1 := h p.1 p.2 hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    by_cases h2 : p.2 ∈ Θ
    · simp [h1.2 h2, h2, density_radial]
    · have : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∉ S := fun h3 => h2 (h1.1 h3)
      simp [this, h2]
  rw [e2, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul mr.aemeasurable (measurable_one.indicator hΘ).aemeasurable,
    lintegral_indicator_one hΘ, Measure.restrict_apply hΘ]

/-- The angle is uniformly distributed: the constant is `1/(2π)`, as the whole plane shows. -/
theorem cone {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {Θ : Set ℝ} (hΘ : MeasurableSet Θ)
    (h : ∀ r θ, 0 < r → ((r * Real.cos θ, r * Real.sin θ) ∈ S ↔ θ ∈ Θ)) :
    plane S = volume (Θ ∩ Ioo (-Real.pi) Real.pi) / ENNReal.ofReal (2 * Real.pi) := by
  have h1 := cone_aux .univ .univ fun r θ _ => by simp
  rw [measure_univ, univ_inter, Real.volume_Ioo, sub_neg_eq_add, ← two_mul] at h1
  rw [cone_aux hS hΘ h, ENNReal.eq_inv_of_mul_eq_one_left h1.symm, mul_comm, div_eq_mul_inv]

/-- The angles with `|sin θ| < sin α`. -/
theorem angles {α : ℝ} (h0 : 0 < α) (h1 : α < Real.pi / 2) :
    volume ({θ | |Real.sin θ| < Real.sin α} ∩ Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (4 * α) := by
  have hp := Real.pi_pos
  have key (θ : ℝ) (h2 : 0 ≤ θ) (h3 : θ ≤ Real.pi / 2) : Real.sin θ < Real.sin α ↔ θ < α :=
    Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, h3⟩ ⟨by linarith, h1.le⟩
  have key2 (θ : ℝ) (h2 : 0 ≤ θ) (h3 : θ < Real.pi) :
      Real.sin θ < Real.sin α ↔ θ < α ∨ Real.pi - α < θ := by
    rcases le_total θ (Real.pi / 2) with h4 | h4
    · rw [key θ h2 h4]
      exact ⟨.inl, fun h => h.resolve_right (by linarith)⟩
    · rw [← Real.sin_pi_sub, key _ (by linarith) (by linarith)]
      constructor
      · intro h; right; linarith
      · rintro (h | h) <;> linarith
  have e : {θ | |Real.sin θ| < Real.sin α} ∩ Ioo (-Real.pi) Real.pi =
      (Ioo (-Real.pi) (-Real.pi + α) ∪ Ioo (-α) α) ∪ Ioo (Real.pi - α) Real.pi := by
    ext θ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union]
    rcases le_total 0 θ with h2 | h2
    · constructor
      · rintro ⟨h3, h4, h5⟩
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h2 h5.le), key2 θ h2 h5] at h3
        rcases h3 with h3 | h3
        · exact .inl (.inr ⟨by linarith, h3⟩)
        · exact .inr ⟨h3, h5⟩
      · intro h3
        have h5 : θ < Real.pi := by rcases h3 with (h | h) | h <;> linarith [h.1, h.2]
        refine ⟨?_, by linarith, h5⟩
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h2 h5.le), key2 θ h2 h5]
        rcases h3 with (h | h) | h
        · linarith [h.2]
        · exact .inl h.2
        · exact .inr h.1
    · have e2 : |Real.sin θ| = |Real.sin (-θ)| := by rw [Real.sin_neg, abs_neg]
      rw [e2]
      constructor
      · rintro ⟨h3, h4, h5⟩
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
          key2 (-θ) (by linarith) (by linarith)] at h3
        rcases h3 with h3 | h3
        · exact .inl (.inr ⟨by linarith, by linarith⟩)
        · exact .inl (.inl ⟨h4, by linarith⟩)
      · intro h3
        have h5 : -Real.pi < θ := by rcases h3 with (h | h) | h <;> linarith [h.1, h.2]
        refine ⟨?_, h5, by linarith⟩
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
          key2 (-θ) (by linarith) (by linarith)]
        rcases h3 with (h | h) | h
        · exact .inr (by linarith [h.2])
        · exact .inl (by linarith [h.1])
        · linarith [h.1]
  rw [e, measure_union _ measurableSet_Ioo, measure_union _ measurableSet_Ioo, Real.volume_Ioo,
    Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1; ring
  · exact Set.disjoint_left.2 fun θ h2 h3 => by linarith [h2.2, h3.1]
  · refine Set.disjoint_left.2 fun θ h2 h3 => ?_
    rcases h2 with h2 | h2 <;> linarith [h2.2, h3.1]

/-- `P(√(1-t) |Y| < √t |X|) = (2/π) arcsin √t` for `0 < t < 1`: the event is `|sin θ| < √t`. -/
theorem arcsine_law {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    plane {z | √(1 - t) * |z.2| < √t * |z.1|} = ENNReal.ofReal (2 / Real.pi * Real.arcsin √t) := by
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.2 h0
  have hs1 : √t < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using h1)
  have ha : 0 < Real.arcsin √t := Real.arcsin_pos.2 hs
  have hb : Real.arcsin √t < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hs1
  have hsin : Real.sin (Real.arcsin √t) = √t := Real.sin_arcsin (by linarith) hs1.le
  rw [cone (Θ := {θ | |Real.sin θ| < Real.sin (Real.arcsin √t)})
    (measurableSet_lt (by fun_prop) (by fun_prop)) (measurableSet_lt (by fun_prop) (by fun_prop)),
    angles ha hb, ← ENNReal.ofReal_div_of_pos (by positivity)]
  · congr 1; field_simp; ring
  · intro r θ hr
    simp only [mem_ofPred_eq, hsin, abs_mul, abs_of_pos hr]
    rw [show √(1 - t) * (r * |Real.sin θ|) = r * (√(1 - t) * |Real.sin θ|) by ring,
      show √t * (r * |Real.cos θ|) = r * (√t * |Real.cos θ|) by ring, mul_lt_mul_iff_right₀ hr,
      ← sq_lt_sq₀ (by positivity) (by positivity), ← sq_lt_sq₀ (abs_nonneg _) hs.le, mul_pow, mul_pow,
      Real.sq_sqrt h0.le, Real.sq_sqrt (by linarith), sq_abs, sq_abs]
    have := Real.sin_sq_add_cos_sq θ
    constructor <;> intro h <;> nlinarith

end Arche.Lessons.Brownian.Angle
