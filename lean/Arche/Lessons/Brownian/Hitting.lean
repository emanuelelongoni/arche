import Arche.Lessons.Brownian.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The time at which a level is reached for the first time: `x.prob.brownian.hitting.solution`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Hitting
open Shared StoppingTimes Markov Reflection Arche.Lessons.Brownian.Vector

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {B : ℝ≥0 → Ω → ℝ}

/-- The density of the answer. -/
noncomputable def density (a t : ℝ) : ℝ :=
  if 0 < t then a / √(2 * Real.pi * t ^ 3) * Real.exp (-a ^ 2 / (2 * t)) else 0

/-- `φ`, the standard normal density. -/
noncomputable abbrev φ (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem continuous_φ : Continuous φ := by unfold φ gaussianPDFReal; fun_prop

theorem integral_φ_Ioi : ∫ x in Ioi 0, φ x = 1 / 2 := by
  have h := gaussian_pos (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rw [gaussianReal_apply_eq_integral _ one_ne_zero] at h
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ =>
    gaussianPDFReal_nonneg _ _ _), ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at this

/-- `P(|X| ≥ u) = 2 ∫_u^∞ φ` for `u > 0`. -/
theorem abs_std {u : ℝ} (hu : 0 < u) : gaussianReal 0 1 {x | u ≤ |x|} =
    ENNReal.ofReal (1 - 2 * ∫ x in (0 : ℝ)..u, φ x) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have e : {x : ℝ | u ≤ |x|} = Ici u ∪ (fun x => -x) ⁻¹' Ici u := by
    ext x; exact (le_abs (a := u) (b := x))
  have h1 : gaussianReal 0 1 ((fun x => -x) ⁻¹' Ici u) = gaussianReal 0 1 (Ici u) := by
    rw [← Measure.map_apply measurable_neg measurableSet_Ici, gaussianReal_map_neg, neg_zero]
  have h2 : ∫ x in Ioi u, φ x = 1 / 2 - ∫ x in (0 : ℝ)..u, φ x := by
    rw [← integral_φ_Ioi, intervalIntegral.integral_Ioi_sub_Ioi
      (integrable_gaussianPDFReal 0 1).integrableOn hu.le |>.symm]
    ring
  rw [e, measure_union (Set.disjoint_left.2 fun x (h3 : u ≤ x) (h4 : u ≤ -x) => by linarith)
    (measurable_neg measurableSet_Ici), h1, ← measure_congr Ioi_ae_eq_Ici,
    gaussianReal_apply_eq_integral _ one_ne_zero, ← ENNReal.ofReal_add] <;>
    try exact setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg _ _ _
  congr 1
  rw [h2]; ring

/-! ### Step 1: the distribution -/

theorem std_scale (t : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => √t * x) = gaussianReal 0 t := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext; simp

/-- `P(|B_t| ≥ a) = P(√t |X| ≥ a) = P(a²/X² ≤ t)`. -/
theorem tail_eq (h : IsBrownian B P) {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |B t ω|} = gaussianReal 0 1 {x | a ^ 2 / x ^ 2 ≤ t} := by
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hm : MeasurableSet {x : ℝ | a ≤ |x|} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [show {ω | a ≤ |B t ω|} = B t ⁻¹' {x | a ≤ |x|} from rfl,
    ← Measure.map_apply (h.measurable t) hm, h.law_pos ht, ← std_scale t,
    Measure.map_apply (by fun_prop) hm]
  refine measure_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ) (μ := gaussianReal 0 1))]
    with x hx
  have hx : x ≠ 0 := hx
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h2 : (0 : ℝ) < x ^ 2 := by positivity
  change a ≤ |√t * x| ↔ a ^ 2 / x ^ 2 ≤ t
  rw [div_le_iff₀ h2, ← abs_of_pos ha, ← sq_le_sq, mul_pow, Real.sq_sqrt ht'.le, abs_of_pos ha]

theorem distribution (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {a : ℝ} (ha : 0 < a) :
    P.map (fun ω => (first {a} 0 fun s => B s ω).toReal) =
      (gaussianReal 0 1).map fun x => a ^ 2 / x ^ 2 := by
  have := h.isProbabilityMeasure
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have mτ := (isStoppingTime_first hc (isClosed_singleton (x := a)) 0).measurable h.measurable
  have hf : ∀ᵐ ω ∂P, (first {a} 0 fun s => B s ω) < ∞ := by
    filter_upwards [reaches h hc ha] with ω ⟨t, ht⟩
    exact (first_le zero_le (mem_singleton_iff.2 ht)).trans_lt ENNReal.coe_lt_top
  have m2 : Measurable fun x : ℝ => a ^ 2 / x ^ 2 := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mτ.ennreal_toReal.aemeasurable).2 ‹_›
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply mτ.ennreal_toReal measurableSet_Iic, Measure.map_apply m2 measurableSet_Iic]
  rcases lt_or_ge 0 t with ht | ht
  · lift t to ℝ≥0 using ht.le
    have ht' : 0 < t := by exact_mod_cast ht
    refine Eq.trans ?_ (tail_eq h ht' ha)
    rw [abs_tail h ht' ha, ← max_tail h hc ht' ha]
    refine measure_congr ?_
    filter_upwards [hf] with ω hω
    change (first {a} 0 fun s => B s ω).toReal ≤ t ↔ a ≤ maxTo (fun s => B s ω) t
    rw [le_maxTo_iff_first (hc ω) (h.zero ω) ha, ← ENNReal.toReal_le_toReal hω.ne ENNReal.coe_ne_top,
      ENNReal.coe_toReal]
  · -- both variables are positive almost surely
    trans 0
    · refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hf] with ω hω (h1 : _ ≤ t)
      have h2 := (first_mem isClosed_singleton (hc ω) hω).2
      have h3 : (first {a} 0 fun s => B s ω).toNNReal = 0 := by
        rw [← NNReal.coe_eq_zero]
        exact le_antisymm (h1.trans ht) (NNReal.coe_nonneg _)
      rw [h3, h.zero] at h2
      exact ha.ne (mem_singleton_iff.1 h2)
    · symm
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (measure_singleton (0 : ℝ) (μ := gaussianReal 0 1))] with x hx (h1 : _ ≤ t)
      have hx : x ≠ 0 := hx
      have : 0 < a ^ 2 / x ^ 2 := by positivity
      linarith

/-! ### Step 2: the density -/

/-- `G(t) = P(|X| ≥ a t^{-1/2})` for `t > 0`. -/
noncomputable def G (a t : ℝ) : ℝ := if 0 < t then 1 - 2 * ∫ x in (0 : ℝ)..a / √t, φ x else 0

theorem hasDerivAt_G {a t : ℝ} (ht : 0 < t) : HasDerivAt (G a) (density a t) t := by
  have hs := Real.sqrt_pos.2 ht
  have h1 : HasDerivAt (fun t => a / √t) (a * (-(1 / (2 * √t)) / √t ^ 2)) t := by
    simpa [div_eq_mul_inv] using ((Real.hasDerivAt_sqrt ht.ne').inv hs.ne').const_mul a
  have h2 : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, φ x) (φ (a / √t)) (a / √t) :=
    intervalIntegral.integral_hasDerivAt_right (continuous_φ.intervalIntegrable _ _)
      continuous_φ.stronglyMeasurable.stronglyMeasurableAtFilter continuous_φ.continuousAt
  have h3 := ((h2.comp t h1).const_mul 2).const_sub 1
  refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    simp [G, hs]
  · have e : √(2 * Real.pi * t ^ 3) = √(2 * Real.pi) * (√t * t) := by
      rw [Real.sqrt_mul (by positivity), show t ^ 3 = t * t ^ 2 by ring, Real.sqrt_mul ht.le,
        Real.sqrt_sq ht.le]
    have hp : 0 < √(2 * Real.pi) := by positivity
    simp only [density, ht, ite_true, φ, gaussianPDFReal, e, NNReal.coe_one, mul_one, sub_zero,
      div_pow, Real.sq_sqrt ht.le]
    rw [show -(a ^ 2 / t) / 2 = -a ^ 2 / (2 * t) by field_simp]
    field_simp

theorem density_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ density a t := by
  unfold density; split_ifs <;> positivity

theorem continuousOn_G {a : ℝ} (ha : 0 < a) (t : ℝ) : ContinuousOn (G a) (Icc 0 t) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs
  · have h1 : Tendsto (fun u => 1 - 2 * ∫ x in (0 : ℝ)..u, φ x) atTop (𝓝 (1 - 2 * (1 / 2))) := by
      rw [← integral_φ_Ioi]
      exact ((intervalIntegral_tendsto_integral_Ioi 0 (integrable_gaussianPDFReal 0 1).integrableOn
        tendsto_id).const_mul 2).const_sub 1
    have h2 : Tendsto (fun s => a / √s) (𝓝[>] 0) atTop := by
      have h3 : Tendsto (fun s => √s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact Real.sqrt_pos.2 hs
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h3).const_mul_atTop ha
    have h4 : ContinuousWithinAt (G a) (Ioi 0) 0 := by
      have := h1.comp h2
      rw [show (1 : ℝ) - 2 * (1 / 2) = G a 0 by simp [G]] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [G, hs]
    exact (continuousWithinAt_Ioi_iff_Ici.1 h4).mono Icc_subset_Ici_self
  · exact (hasDerivAt_G hs).continuousAt.continuousWithinAt

theorem tail_G {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    gaussianReal 0 1 {x | a ^ 2 / x ^ 2 ≤ t} = ENNReal.ofReal (G a t) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hs := Real.sqrt_pos.2 ht
  rw [G, ite_eq_left ht, ← abs_std (div_pos ha hs)]
  refine measure_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ) (μ := gaussianReal 0 1))]
    with x hx
  have hx : x ≠ 0 := hx
  have h2 : (0 : ℝ) < x ^ 2 := by positivity
  change a ^ 2 / x ^ 2 ≤ t ↔ a / √t ≤ |x|
  rw [div_le_iff₀ h2, div_le_iff₀ hs, ← abs_of_pos hs, ← abs_mul, ← abs_of_pos ha, ← sq_le_sq,
    mul_pow, Real.sq_sqrt ht.le, abs_of_pos ha, mul_comm]

theorem measurable_density (a : ℝ) : Measurable (density a) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem law_density {a : ℝ} (ha : 0 < a) : (gaussianReal 0 1).map (fun x => a ^ 2 / x ^ 2) =
    volume.withDensity fun t => ENNReal.ofReal (density a t) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have m2 : Measurable fun x : ℝ => a ^ 2 / x ^ 2 := by fun_prop
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply m2 measurableSet_Iic, withDensity_apply _ measurableSet_Iic]
  have z : ∀ s ≤ 0, ENNReal.ofReal (density a s) = 0 := fun s hs => by simp [density, hs.not_gt]
  rcases lt_or_ge 0 t with ht | ht
  · refine (tail_G ha ht).trans ?_
    have hi : IntegrableOn (density a) (Ioc 0 t) := intervalIntegral.integrableOn_deriv_of_nonneg
      (continuousOn_G ha t) (fun s hs => hasDerivAt_G hs.1) fun s _ => density_nonneg ha s
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le (continuousOn_G ha t)
      (fun s hs => hasDerivAt_G hs.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2 hi)
    rw [show G a 0 = 0 by simp [G], sub_zero, intervalIntegral.integral_of_le ht.le] at h1
    rw [← h1, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg ha)),
      ← Iic_union_Ioc_eq_Iic ht.le, lintegral_union measurableSet_Ioc
      (Set.disjoint_left.2 fun s (h2 : s ≤ 0) h3 => h3.1.not_ge h2),
      setLIntegral_congr_fun measurableSet_Iic (fun s hs => z s hs), lintegral_zero, zero_add]
  · rw [setLIntegral_congr_fun measurableSet_Iic (fun s hs => z s (le_trans hs ht)), lintegral_zero]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (measure_singleton (0 : ℝ) (μ := gaussianReal 0 1))] with x hx (h1 : _ ≤ t)
    have hx : x ≠ 0 := hx
    have : 0 < a ^ 2 / x ^ 2 := by positivity
    linarith

/-! ### Step 3: the mean -/

theorem mean_infinite {a : ℝ} (ha : 0 < a) :
    ∫⁻ t, ENNReal.ofReal t * ENNReal.ofReal (density a t) = ∞ := by
  -- For `t ≥ 1` the integrand is at least `c / √t`.
  let c := a / √(2 * Real.pi) * Real.exp (-a ^ 2 / 2)
  have hc : 0 < c := by positivity
  have h1 : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (c * t ^ (-(1 / 2) : ℝ)) ≤
      ENNReal.ofReal t * ENNReal.ofReal (density a t) := by
    intro t (ht : 1 < t)
    have h0 : 0 < t := one_pos.trans ht
    rw [← ENNReal.ofReal_mul h0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : √(2 * Real.pi * t ^ 3) = √(2 * Real.pi) * (√t * t) := by
      rw [Real.sqrt_mul (by positivity), show t ^ 3 = t * t ^ 2 by ring, Real.sqrt_mul h0.le,
        Real.sqrt_sq h0.le]
    have h2 : Real.exp (-a ^ 2 / 2) ≤ Real.exp (-a ^ 2 / (2 * t)) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg a) two_pos (by linarith)
    have h3 : t * density a t =
        a / √(2 * Real.pi) * Real.exp (-a ^ 2 / (2 * t)) * (√t)⁻¹ := by
      have := Real.sqrt_pos.2 h0
      have : 0 < √(2 * Real.pi) := by positivity
      rw [density, ite_eq_left h0, e]
      field_simp
    rw [h3, Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow]
    simp only [c]
    gcongr
  by_contra h2
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -(1 / 2)) (by norm_num) ?_
  have h3 : IntegrableOn (fun t : ℝ => c * t ^ (-(1 / 2) : ℝ)) (Ioi 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact ((setLIntegral_mono' measurableSet_Ioi h1).trans (setLIntegral_le_lintegral _ _)).trans_lt
        (lt_top_iff_ne_top.2 h2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have : 0 < t := one_pos.trans ht
      positivity
  refine (Integrable.const_mul h3 c⁻¹).congr (ae_of_all _ fun t => ?_)
  simp only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- `x.prob.brownian.hitting.solution`: `τ_a` is the first time with `B = a`, and `∞` if there is
none. -/
theorem solution (h : IsBrownian B P) {a : ℝ} (ha : 0 < a) :
    (∀ᵐ ω ∂P, first {a} 0 (fun s => B s ω) < ∞) ∧
    AEMeasurable (fun ω => first {a} 0 fun s => B s ω) P ∧
    P.map (fun ω => (first {a} 0 fun s => B s ω).toReal) =
      volume.withDensity (fun t => ENNReal.ofReal (density a t)) ∧
    ∫⁻ ω, first {a} 0 (fun s => B s ω) ∂P = ∞ ∧
    ∀ (X : Ω' → ℝ), AEMeasurable X P' → P'.map X = gaussianReal 0 1 →
      P.map (fun ω => (first {a} 0 fun s => B s ω).toReal) = P'.map fun ω => a ^ 2 / X ω ^ 2 := by
  -- Change `B` on a set of probability `0` such that all paths are continuous.
  obtain ⟨B', h', hc, e⟩ := exists_continuous h
  have e1 : (fun ω => first {a} 0 fun s => B' s ω) =ᵐ[P] fun ω => first {a} 0 fun s => B s ω := by
    filter_upwards [e] with ω hω
    simp only [hω]
  have mτ := (isStoppingTime_first hc (isClosed_singleton (x := a)) 0).measurable h'.measurable
  have hf : ∀ᵐ ω ∂P, first {a} 0 (fun s => B s ω) < ∞ := by
    filter_upwards [(reflection h).2.2] with ω hω
    obtain ⟨t, ht⟩ := hω a
    exact (first_le zero_le (mem_singleton_iff.2 ht)).trans_lt ENNReal.coe_lt_top
  have h1 : P.map (fun ω => (first {a} 0 fun s => B s ω).toReal) =
      (gaussianReal 0 1).map fun x => a ^ 2 / x ^ 2 := by
    rw [← distribution h' hc ha]
    exact Measure.map_congr (by filter_upwards [e1] with ω hω; simp only [hω])
  refine ⟨hf, ⟨_, mτ, e1.symm⟩, h1.trans (law_density ha), ?_, fun X mX hX => ?_⟩
  · have m : AEMeasurable (fun ω => (first {a} 0 fun s => B s ω).toReal) P :=
      ENNReal.measurable_toReal.comp_aemeasurable ⟨_, mτ, e1.symm⟩
    rw [← mean_infinite ha]
    have h2 : ∫⁻ ω, first {a} 0 (fun s => B s ω) ∂P =
        ∫⁻ t, ENNReal.ofReal t ∂P.map fun ω => (first {a} 0 fun s => B s ω).toReal := by
      rw [lintegral_map' (by fun_prop) m]
      refine lintegral_congr_ae ?_
      filter_upwards [hf] with ω hω
      rw [ENNReal.ofReal_toReal hω.ne]
    rw [h2, h1.trans (law_density ha), lintegral_withDensity_eq_lintegral_mul _
      (measurable_density a).ennreal_ofReal (by fun_prop)]
    exact lintegral_congr fun t => by rw [Pi.mul_apply, mul_comm]
  · rw [h1, ← hX, AEMeasurable.map_map_of_aemeasurable (by fun_prop) mX]
    rfl

end Arche.Lessons.Brownian.Hitting
