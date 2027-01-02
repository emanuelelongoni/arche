import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import Arche.Lessons.Next.N14Return.NearStart

/-! Subtract the reciprocal and halve (`x.ana.recurrence.halve.solution`). -/

namespace Arche.Lessons.Next.N14Return.Halve

open _root_.MeasureTheory Set Filter Real
open scoped Topology ENNReal

/-- The step `T(x) = (x - 1/x)/2` for `x ≠ 0`, and `T(0) = 0`. -/
noncomputable def T (x : ℝ) : ℝ := if x = 0 then 0 else 1 / 2 * (x - 1 / x)

/-- The measure `ν(B) = (1/π) ∫_B dx/(1+x²)`. -/
noncomputable def nu : Measure ℝ :=
  ENNReal.ofReal (1 / π) • volume.withDensity fun x => ENNReal.ofReal (1 / (1 + x ^ 2))

/-! ### Step 1 -/

theorem sin_ne {θ : ℝ} (h : θ ∈ Ioo 0 π) : sin θ ≠ 0 := (sin_pos_of_mem_Ioo h).ne'

theorem cos_ne {θ : ℝ} (h : θ ∈ Ioo 0 π) (h2 : θ ≠ π / 2) : cos θ ≠ 0 := by
  intro hc
  refine h2 (injOn_cos ⟨h.1.le, h.2.le⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_)
  rw [hc, cos_pi_div_two]

/-- Step 1. `T(cot θ) = cot 2θ`, by `cot 2θ = (cot²θ - 1)/(2 cot θ)`. -/
theorem step1 {θ : ℝ} (h : θ ∈ Ioo 0 π) (h2 : θ ≠ π / 2) : T (cot θ) = cot (2 * θ) := by
  have hs := sin_ne h
  have hc := cos_ne h h2
  have hcot : cot θ ≠ 0 := by rw [cot_eq_cos_div_sin]; exact div_ne_zero hc hs
  have hform : cot (2 * θ) = (cot θ ^ 2 - 1) / (2 * cot θ) := by
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_two_mul', sin_two_mul]
    field_simp
  rw [hform, T, ite_eq_right hcot]
  field_simp

/-- The cotangent has the period `π`. -/
theorem cot_sub_pi (θ : ℝ) : cot (θ - π) = cot θ := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_sub_pi, sin_sub_pi, neg_div_neg_eq]

/-! ### Step 2 -/

theorem cot_injOn : InjOn cot (Ioo 0 π) := by
  intro a ha b hb h
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_eq_div_iff (sin_ne ha) (sin_ne hb)] at h
  have h0 : sin (b - a) = 0 := by rw [sin_sub]; linarith
  have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [ha.2, hb.1]) (by linarith [ha.1, hb.2])).1 h0
  linarith

theorem cot_image : cot '' Ioo 0 π = univ := by
  refine eq_univ_of_forall fun x => ⟨π / 2 - arctan x, ⟨?_, ?_⟩, ?_⟩
  · linarith [arctan_lt_pi_div_two x]
  · linarith [neg_pi_div_two_lt_arctan x]
  · rw [cot_eq_cos_div_sin, cos_pi_div_two_sub, sin_pi_div_two_sub, ← tan_eq_sin_div_cos,
      tan_arctan]

theorem cot_deriv {θ : ℝ} (h : θ ∈ Ioo 0 π) : HasDerivAt cot (-(1 + cot θ ^ 2)) θ := by
  have hs := sin_ne h
  have h1 := (hasDerivAt_cos θ).div (hasDerivAt_sin θ) hs
  have h2 : cot = cos / sin := by ext x; exact cot_eq_cos_div_sin x
  rw [h2]
  convert h1 using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem cot_measurable : Measurable cot := by
  have h2 : cot = fun x => cos x / sin x := by ext x; exact cot_eq_cos_div_sin x
  rw [h2]; fun_prop

/-- By substitution `ν(B)` is the length of the set of the angles `θ` with `cot θ ∈ B`,
divided by `π`. -/
theorem nu_apply {B : Set ℝ} (hB : MeasurableSet B) :
    nu B = ENNReal.ofReal (1 / π) * volume (cot ⁻¹' B ∩ Ioo 0 π) := by
  rw [nu, _root_.smul_apply, smul_eq_mul, withDensity_apply _ hB, ← lintegral_indicator hB,
    ← setLIntegral_univ, ← cot_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun θ hθ => (cot_deriv hθ).hasDerivWithinAt) cot_injOn,
    ← Measure.restrict_apply (cot_measurable hB), ← lintegral_indicator_one (cot_measurable hB)]
  congr 1
  refine lintegral_congr fun θ => ?_
  have hp : 0 < 1 + cot θ ^ 2 := by positivity
  by_cases h : cot θ ∈ B
  · rw [indicator_of_mem h, indicator_of_mem (show θ ∈ cot ⁻¹' B from h), abs_neg,
      abs_of_pos hp, ← ENNReal.ofReal_mul hp.le, mul_one_div_cancel hp.ne']
    simp
  · rw [indicator_of_notMem h, indicator_of_notMem (show θ ∉ cot ⁻¹' B from h), mul_zero]

theorem nu_univ : nu univ = 1 := by
  rw [nu_apply MeasurableSet.univ, preimage_univ, univ_inter, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel pi_pos.ne', ENNReal.ofReal_one]

instance : IsProbabilityMeasure nu := ⟨nu_univ⟩

theorem T_measurable : Measurable T :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- Doubling modulo `π` preserves length: a set `S` of angles has as its preimage two sets of half
the length. -/
theorem doubling (S : Set ℝ) (hS : MeasurableSet S) (hSπ : S ⊆ Ioo 0 π) :
    volume (((fun θ => 2 * θ) ⁻¹' S) ∪ ((fun θ => 2 * θ) ⁻¹' ((fun θ => θ + -π) ⁻¹' S))) =
      volume S := by
  have hm : Measurable fun θ : ℝ => 2 * θ := measurable_const_mul 2
  have hm' : Measurable fun θ : ℝ => θ + -π := measurable_id.add_const (-π)
  rw [measure_union _ (hm (hm' hS)),
    Real.volume_preimage_mul_left (by norm_num), Real.volume_preimage_mul_left (by norm_num),
    measure_preimage_add_right, ← add_mul, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  · norm_num
  · rw [Set.disjoint_left]
    intro θ h1 h2
    have := (hSπ h1).2
    have := (hSπ h2).1
    simp only at *
    linarith

/-- Step 2, part (b). -/
theorem preserves : MeasurePreserving T nu nu := by
  refine ⟨T_measurable, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply T_measurable hB, nu_apply (T_measurable hB), nu_apply hB]
  congr 1
  rw [← doubling (cot ⁻¹' B ∩ Ioo 0 π) ((cot_measurable hB).inter measurableSet_Ioo)
    inter_subset_right]
  -- in terms of the angle, `T` is the doubling, up to the point `π/2`
  have hset : (cot ⁻¹' (T ⁻¹' B) ∩ Ioo 0 π) \ {π / 2} =
      ((fun θ => 2 * θ) ⁻¹' (cot ⁻¹' B ∩ Ioo 0 π)) ∪
        ((fun θ => 2 * θ) ⁻¹' ((fun θ => θ + -π) ⁻¹' (cot ⁻¹' B ∩ Ioo 0 π))) := by
    ext θ
    simp only [Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_union,
      ← sub_eq_add_neg, cot_sub_pi]
    constructor
    · rintro ⟨⟨hB', hθ⟩, h2⟩
      rw [step1 hθ h2] at hB'
      rcases lt_or_gt_of_ne h2 with h | h
      · exact Or.inl ⟨hB', by linarith [hθ.1], by linarith⟩
      · exact Or.inr ⟨hB', by linarith, by linarith [hθ.2]⟩
    · rintro (⟨hB', h1, h2⟩ | ⟨hB', h1, h2⟩)
      · have hθ : θ ∈ Ioo 0 π := ⟨by linarith, by linarith⟩
        have h3 : θ ≠ π / 2 := by intro h; linarith
        exact ⟨⟨by rw [step1 hθ h3]; exact hB', hθ⟩, h3⟩
      · have hθ : θ ∈ Ioo 0 π := ⟨by linarith [pi_pos], by linarith⟩
        have h3 : θ ≠ π / 2 := by intro h; linarith
        exact ⟨⟨by rw [step1 hθ h3]; exact hB', hθ⟩, h3⟩
  rw [← hset, measure_sdiff_null (measure_singleton _)]

/-! ### Step 3 -/

/-- As `1/(1+x²)` is positive, a set with `ν(Z) = 0` has the length `0`. -/
theorem ae_of_nu {p : ℝ → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ x : ℝ, p x := by
  have hc : ENNReal.ofReal (1 / π) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [nu, Measure.ae_ennreal_smul_measure_iff hc, ae_withDensity_iff (by fun_prop)] at h
  filter_upwards [h] with x hx
  exact hx (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-! ### Step 4 -/

theorem cot_third : cot (π / 3) = 1 / √3 := by
  rw [cot_eq_cos_div_sin, cos_pi_div_three, sin_pi_div_three]; field_simp

theorem cot_two_thirds : cot (2 * (π / 3)) = -(1 / √3) := by
  have h : 2 * (π / 3) = π - π / 3 := by ring
  rw [cot_eq_cos_div_sin, h, cos_pi_sub, sin_pi_sub, neg_div, ← cot_eq_cos_div_sin, cot_third]

/-- Step 4: the angle `π/3` is doubled to `2π/3`, and this to `4π/3`, which is `π/3` modulo `π`. -/
theorem step4 : T (1 / √3) = -(1 / √3) ∧ T (-(1 / √3)) = 1 / √3 := by
  have hp := pi_pos
  constructor
  · rw [← cot_third, step1 ⟨by linarith, by linarith⟩ (by intro h; linarith), cot_two_thirds,
      cot_third]
  · rw [← cot_two_thirds, step1 ⟨by linarith, by linarith⟩ (by intro h; linarith),
      ← cot_sub_pi, show 2 * (2 * (π / 3)) - π = π / 3 by ring, cot_third]

/-- `x.ana.recurrence.halve.solution`.
(a) `T(cot θ) = cot 2θ`, and the angle in `(0,π)` that belongs to `T(cot θ)` is `2θ` or `2θ - π`.
(b) `T` preserves `ν`, and `ν(ℝ) = 1`; `ν(B)` is the length of the angles of `B`, divided by `π`.
(c) For almost every start, for `ν` and also for length, there are times `n₁ < n₂ < ⋯` at which the
orbit tends to the start.
(d) `1/√3` goes to `-1/√3` and back. -/
theorem solution :
    (∀ θ ∈ Ioo 0 π, θ ≠ π / 2 → T (cot θ) = cot (2 * θ) ∧
      ∀ φ ∈ Ioo 0 π, cot φ = T (cot θ) ↔ φ = if θ < π / 2 then 2 * θ else 2 * θ - π) ∧
    ((∀ B, MeasurableSet B →
        nu B = ENNReal.ofReal (1 / π) * ∫⁻ x in B, ENNReal.ofReal (1 / (1 + x ^ 2)) ∧
        nu B = ENNReal.ofReal (1 / π) * volume (cot ⁻¹' B ∩ Ioo 0 π)) ∧
      MeasurePreserving T nu nu ∧ nu univ = 1) ∧
    ((∀ᵐ x ∂nu, ∃ n : ℕ → ℕ, 1 ≤ n 0 ∧ StrictMono n ∧
        Tendsto (fun k => T^[n k] x) atTop (𝓝 x)) ∧
      ∀ᵐ x : ℝ, ∃ n : ℕ → ℕ, 1 ≤ n 0 ∧ StrictMono n ∧
        Tendsto (fun k => T^[n k] x) atTop (𝓝 x)) ∧
    (T (1 / √3) = -(1 / √3) ∧ T^[2] (1 / √3) = 1 / √3 ∧ T (1 / √3) ≠ 1 / √3) := by
  refine ⟨fun θ hθ h2 => ⟨step1 hθ h2, fun φ hφ => ?_⟩, ⟨fun B hB => ⟨?_, nu_apply hB⟩,
    preserves, nu_univ⟩, ⟨NearStart.near_start preserves,
    ae_of_nu (NearStart.near_start preserves)⟩, step4.1, ?_, ?_⟩
  · have hψ : (if θ < π / 2 then 2 * θ else 2 * θ - π) ∈ Ioo 0 π ∧
        cot (if θ < π / 2 then 2 * θ else 2 * θ - π) = cot (2 * θ) := by
      split_ifs with h
      · exact ⟨⟨by linarith [hθ.1], by linarith⟩, rfl⟩
      · have h' : π / 2 < θ := lt_of_le_of_ne (not_lt.1 h) h2.symm
        exact ⟨⟨by linarith, by linarith [hθ.2]⟩, cot_sub_pi _⟩
    rw [step1 hθ h2, ← hψ.2]
    exact ⟨fun h => cot_injOn hφ hψ.1 h, fun h => by rw [h]⟩
  · rw [nu, _root_.smul_apply, smul_eq_mul, withDensity_apply _ hB]
  · change T (T (1 / √3)) = _
    rw [step4.1, step4.2]
  · rw [step4.1]
    have : (0 : ℝ) < 1 / √3 := by positivity
    linarith

end Arche.Lessons.Next.N14Return.Halve
