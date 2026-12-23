import Arche.Lessons.Brownian.Markov
import Mathlib.Topology.Order.IntermediateValue

/-! The reflection principle: `prob.brownian.reflection.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Reflection
open Shared StoppingTimes Restart Markov Arche.Lessons.Brownian.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

theorem toNNReal_le {x : ℝ≥0∞} {t : ℝ≥0} (h : x ≤ t) : x.toNNReal ≤ t := by
  simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top h

/-- `max_{s ≤ t} f(s)`, written as a supremum. -/
noncomputable def maxTo (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sSup (f '' Iic t)

theorem compact_Iic (t : ℝ≥0) : IsCompact (Iic t) := by
  rw [← Icc_bot]; exact isCompact_Icc

/-- For a continuous function it is a maximum. -/
theorem isGreatest_maxTo {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IsGreatest (f '' Iic t) (maxTo f t) :=
  ((compact_Iic t).image hf).isGreatest_sSup ⟨f 0, 0, mem_Iic.2 zero_le, rfl⟩

theorem le_maxTo_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) {t : ℝ≥0} {a : ℝ} :
    a ≤ maxTo f t ↔ ∃ s ≤ t, a ≤ f s := by
  constructor
  · intro h
    obtain ⟨s, hs, e⟩ := (isGreatest_maxTo hf t).1
    exact ⟨s, hs, e ▸ h⟩
  · rintro ⟨s, hs, h⟩
    exact h.trans ((isGreatest_maxTo hf t).2 ⟨s, hs, rfl⟩)

/-- A path from below `a` that is above `a` at the time `s` is `a` at some time up to `s`. -/
theorem exists_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) {q s : ℝ≥0} (hq : q ≤ s) {a : ℝ}
    (h0 : f q ≤ a) (h : a ≤ f s) : ∃ r, q ≤ r ∧ r ≤ s ∧ f r = a := by
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hq hf.continuousOn ⟨h0, h⟩
  exact ⟨r, hr.1, hr.2, e⟩

/-- `max_{s ≤ t} B_s ≥ a` means that the first time with `B = a` is at most `t`. -/
theorem le_maxTo_iff_first {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {t : ℝ≥0} {a : ℝ}
    (ha : 0 < a) : a ≤ maxTo f t ↔ first {a} 0 f ≤ t := by
  rw [le_maxTo_iff hf]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨r, -, h1, h2⟩ := exists_eq hf (zero_le : 0 ≤ s) (h0.trans_le ha.le) h
    exact (first_le zero_le h2).trans (by exact_mod_cast h1.trans hs)
  · intro h
    have hm := first_mem isClosed_singleton hf (h.trans_lt ENNReal.coe_lt_top)
    exact ⟨_, toNNReal_le h, (mem_singleton_iff.1 hm.2).ge⟩

/-! ### The value of a path at a random time -/

/-- The value `w(s)`, written as an upper limit of the values at the dyadic times `s_k`. -/
noncomputable def value (p : ℝ≥0 × (ℝ≥0 → ℝ)) : ℝ := limsup (fun k => p.2 (up k p.1)) atTop

theorem measurable_value : Measurable value := by
  refine Measurable.limsup fun k => ?_
  have h1 : Measurable fun p : ℕ × (ℝ≥0 → ℝ) => p.2 ((p.1 + 1 : ℕ) / 2 ^ k) :=
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply (((n + 1 : ℕ) : ℝ≥0) / 2 ^ k) : Measurable fun x : ℝ≥0 → ℝ => x _)
  exact h1.comp (((Nat.measurable_floor.comp (measurable_const_mul _)).comp measurable_fst).prodMk
    measurable_snd)

theorem value_eq {w : ℝ≥0 → ℝ} (hw : Continuous w) (s : ℝ≥0) : value (s, w) = w s :=
  ((hw.tendsto s).comp (tendsto_up s)).limsup_eq

/-! ### Step 1 -/

theorem null_point (h : IsBrownian B P) {t : ℝ≥0} (ht : 0 < t) (c : ℝ) : ∀ᵐ ω ∂P, B t ω ≠ c := by
  have := nullSingletonClass_gaussianReal (μ := 0) ht.ne'
  have h1 : P (B t ⁻¹' {c}) = 0 := by
    rw [← Measure.map_apply (h.measurable t) (measurableSet_singleton c), h.law_pos ht,
      measure_singleton]
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- The minimum of `t` and the first time with `B = a`. -/
noncomputable def visit (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  min (first {a} 0 fun s => B s ω) t

theorem isStoppingTime_visit (hc : ∀ ω, Continuous fun t => B t ω) (a : ℝ) (t : ℝ≥0) :
    IsStoppingTime B (visit B a t) :=
  (isStoppingTime_first hc isClosed_singleton 0).min (isStoppingTime_const _)

/-- `(τ, W)` and `(τ, -W)` have the same distribution. -/
theorem same_pair (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime B τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) :
    P.map (fun ω => (τ ω, fun t => after B τ t ω)) =
      P.map (fun ω => (τ ω, fun t => -after B τ t ω)) := by
  have := h.isProbabilityMeasure
  obtain ⟨hW, hi⟩ := restart h hc hτ hf
  have mτ := hτ.measurable h.measurable
  have mW : Measurable fun ω t => after B τ t ω := measurable_pi_iff.2 hW.measurable
  have mW' : Measurable fun ω t => -after B τ t ω := measurable_pi_iff.2 (neg hW).measurable
  have i1 : IndepFun τ (fun ω t => after B τ t ω) P := (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left hi (hτ.measurable_pastAt h.measurable).comap_le)
  have i2 : IndepFun τ (fun ω t => -after B τ t ω) P :=
    i1.comp measurable_id (measurable_pi_iff.2 fun t => (measurable_pi_apply t).neg :
      Measurable fun (x : ℝ≥0 → ℝ) t => -x t)
  rw [i1.map_prod_eq_prod_map_map mτ.aemeasurable mW.aemeasurable,
    i2.map_prod_eq_prod_map_map mτ.aemeasurable mW'.aemeasurable, law_eq hW (neg hW)]

theorem step1 (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {t : ℝ≥0} (ht : 0 < t)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ a) :
    P {ω | a ≤ maxTo (fun s => B s ω) t ∧ B t ω ≤ b} = P {ω | 2 * a - b ≤ B t ω} := by
  let τ := visit B a t
  have hτ : IsStoppingTime B τ := isStoppingTime_visit hc a t
  have hle (ω : Ω) : τ ω ≤ t := min_le_right _ _
  have hf (ω : Ω) : τ ω < ∞ := (hle ω).trans_lt ENNReal.coe_lt_top
  have hW := (restart h hc hτ (ae_of_all _ hf)).1
  -- If `τ < t`, then `B_τ = a` and `B_t = a + W_{t-τ}`.
  have h1 (ω : Ω) (hω : τ ω < t) : after B τ (t - (τ ω).toNNReal) ω = B t ω - a := by
    have e : τ ω = first {a} 0 fun s => B s ω := by
      refine min_eq_left (le_of_lt ?_)
      by_contra h2
      exact hω.not_ge (le_min (not_lt.1 h2) le_rfl)
    have h2 := (first_mem isClosed_singleton (hc ω) (e ▸ hf ω)).2
    rw [← e, mem_singleton_iff] at h2
    rw [after, h2, add_tsub_cancel_of_le (toNNReal_le (hle ω))]
  -- Up to the event `B_t = a` the maximum is at least `a` if and only if `τ < t`.
  have h2 : ∀ᵐ ω ∂P, a ≤ maxTo (fun s => B s ω) t ↔ τ ω < t := by
    filter_upwards [null_point h ht a] with ω hω
    rw [le_maxTo_iff_first (hc ω) (h.zero ω) ha]
    refine ⟨fun h3 => min_lt_of_left_lt (lt_of_le_of_ne h3 fun e => hω ?_), fun h3 => ?_⟩
    · have := (first_mem isClosed_singleton (hc ω) (e ▸ ENNReal.coe_lt_top)).2
      rwa [e, ENNReal.toNNReal_coe, mem_singleton_iff] at this
    · by_contra h4
      exact h3.not_ge (le_min (not_le.1 h4).le le_rfl)
  let C : Set (ℝ≥0∞ × (ℝ≥0 → ℝ)) := {p | p.1 < t ∧ value (t - p.1.toNNReal, p.2) ≤ b - a}
  have hC : MeasurableSet C := by
    refine (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_le (measurable_value.comp ?_) measurable_const)
    exact (measurable_const.sub measurable_fst.ennreal_toNNReal).prodMk measurable_snd
  have m1 : Measurable fun ω => (τ ω, fun s => after B τ s ω) :=
    (hτ.measurable h.measurable).prodMk (measurable_pi_iff.2 hW.measurable)
  have m2 : Measurable fun ω => (τ ω, fun s => -after B τ s ω) :=
    (hτ.measurable h.measurable).prodMk (measurable_pi_iff.2 (neg hW).measurable)
  have key := congrArg (fun μ => μ C) (same_pair h hc hτ (ae_of_all _ hf))
  rw [Measure.map_apply m1 hC, Measure.map_apply m2 hC] at key
  have cW (ω : Ω) : Continuous fun s => after B τ s ω := continuous_after hc τ ω
  refine (measure_congr ?_).trans (key.trans (measure_congr ?_))
  · filter_upwards [h2] with ω h3
    simp only [C, mem_ofPred_eq, mem_preimage, value_eq (cW ω), h3]
    refine and_congr_right fun h4 => ?_
    rw [h1 ω h4]
    exact (sub_le_sub_iff_right a).symm
  · filter_upwards [h2] with ω h3
    have h6 : value (t - (τ ω).toNNReal, fun s => -after B τ s ω) =
      -after B τ (t - (τ ω).toNNReal) ω := value_eq (cW ω).neg _
    simp only [C, mem_ofPred_eq, mem_preimage, h6]
    constructor
    · rintro ⟨h4, h5⟩
      rw [h1 ω h4] at h5
      linarith
    · intro h4
      have h5 : τ ω < t := h3.1 ((le_maxTo_iff (hc ω)).2 ⟨t, le_rfl, by linarith⟩)
      refine ⟨h5, ?_⟩
      rw [h1 ω h5]
      linarith

/-! ### Step 2 -/

theorem law_neg (h : IsBrownian B P) {t : ℝ≥0} (ht : 0 < t) {C : Set ℝ} (hC : MeasurableSet C) :
    P {ω | -B t ω ∈ C} = P {ω | B t ω ∈ C} := by
  have := (h.law_pos ht).trans ((neg h).law_pos ht).symm
  have := congrArg (fun μ => μ C) this
  rw [Measure.map_apply (h.measurable t) hC, Measure.map_apply ((neg h).measurable t) hC] at this
  exact this.symm

/-- `P(|B_t| ≥ a) = 2 P(B_t ≥ a)`. -/
theorem abs_tail (h : IsBrownian B P) {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |B t ω|} = 2 * P {ω | a ≤ B t ω} := by
  have e : {ω | a ≤ |B t ω|} = {ω | a ≤ B t ω} ∪ {ω | a ≤ -B t ω} := by
    ext ω; simp [le_abs]
  rw [e, measure_union (Set.disjoint_left.2 fun ω (h1 : a ≤ _) (h2 : a ≤ _) => by linarith)
    (measurableSet_le measurable_const (neg h |>.measurable t)), two_mul]
  congr 1
  exact law_neg h ht measurableSet_Ici

theorem max_tail (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {t : ℝ≥0} (ht : 0 < t)
    {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ maxTo (fun s => B s ω) t} = 2 * P {ω | a ≤ B t ω} := by
  have h1 := step1 h hc ht ha le_rfl
  rw [show 2 * a - a = a by ring] at h1
  have h2 : P {ω | a ≤ maxTo (fun s => B s ω) t ∧ a < B t ω} = P {ω | a ≤ B t ω} := by
    refine measure_congr ?_
    filter_upwards [null_point h ht a] with ω hω
    exact ⟨fun h3 => h3.2.le, fun h3 => ⟨(le_maxTo_iff (hc ω)).2 ⟨t, le_rfl, h3⟩,
      lt_of_le_of_ne h3 hω.symm⟩⟩
  rw [two_mul]
  nth_rewrite 2 [← h2]
  rw [← h1, ← measure_union (Set.disjoint_left.2 fun ω (h3 : _ ∧ _) (h4 : _ ∧ _) => h3.2.not_gt h4.2)]
  · congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_union, ← and_or_left, le_or_gt, and_true]
  · suffices hm : MeasurableSet {ω | a ≤ maxTo (fun s => B s ω) t} from
      hm.inter (measurableSet_lt measurable_const (h.measurable t))
    simp only [le_maxTo_iff_first (hc _) (h.zero _) ha]
    exact measurableSet_le ((isStoppingTime_first hc isClosed_singleton 0).measurable h.measurable)
      measurable_const

/-- `P(|B_t| ≥ a) = P(|B_1| ≥ a/√t) → 1`, here for `t = (n+1)²`. -/
theorem abs_tail_tendsto (h : IsBrownian B P) (a : ℝ) :
    Tendsto (fun n : ℕ => P {ω | a ≤ |B (((n : ℝ) + 1) ^ 2).toNNReal ω|}) atTop (𝓝 1) := by
  have := h.isProbabilityMeasure
  have e (n : ℕ) : P {ω | a ≤ |B (((n : ℝ) + 1) ^ 2).toNNReal ω|} =
      P {ω | a / (n + 1) ≤ |B 1 ω|} := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h1 := (Scaling.scale h hn.ne').law_pos one_pos
    rw [← h.law_pos one_pos] at h1
    have h2 := congrArg (fun μ => μ {x | a / (n + 1) ≤ |x|}) h1
    have hm : MeasurableSet {x : ℝ | a / (n + 1) ≤ |x|} := measurableSet_le (by fun_prop) (by fun_prop)
    simp only [mul_one] at h2
    rw [Measure.map_apply ((h.measurable _).const_mul _) hm, Measure.map_apply (h.measurable _) hm] at h2
    rw [← show _ = P {ω | a / (n + 1) ≤ |B 1 ω|} from h2]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, abs_mul, abs_of_pos (one_div_pos.2 hn)]
    rw [div_le_iff₀ hn]
    field_simp
  simp_rw [e]
  -- the events increase to an event that contains `B_1 ≠ 0`
  have mono : Monotone fun n : ℕ => {ω | a / ((n : ℝ) + 1) ≤ |B 1 ω|} ∩ {ω | B 1 ω ≠ 0} := by
    rintro n m hnm ω ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases le_total a 0 with ha | ha
    · exact (div_nonpos_of_nonpos_of_nonneg ha (by positivity)).trans (abs_nonneg _)
    · exact le_trans (div_le_div_of_nonneg_left ha (by positivity) (by gcongr)) h1
  have h0 := null_point h one_pos 0
  have lim := tendsto_measure_iUnion_atTop (μ := P) mono
  have e1 : P (⋃ n : ℕ, {ω | a / ((n : ℝ) + 1) ≤ |B 1 ω|} ∩ {ω | B 1 ω ≠ 0}) = 1 := by
    refine (measure_congr (eventuallyEqSet_univ.2 ?_)).trans measure_univ
    filter_upwards [h0] with ω hω
    have h2 : Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat a |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => by simp
    obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (abs_pos.2 hω))).exists
    exact mem_iUnion.2 ⟨n, hn.le, hω⟩
  rw [e1] at lim
  refine lim.congr fun n => measure_congr ?_
  filter_upwards [h0] with ω hω
  exact and_iff_left hω

/-- Each `a > 0` is reached almost surely. -/
theorem reaches (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∃ t, B t ω = a := by
  have := h.isProbabilityMeasure
  have mτ := (isStoppingTime_first hc (isClosed_singleton (x := a)) 0).measurable h.measurable
  have h1 : P {ω | first {a} 0 (fun s => B s ω) < ∞} = 1 := by
    refine le_antisymm prob_le_one (le_of_tendsto' (abs_tail_tendsto h a) fun n => ?_)
    have hn : 0 < (((n : ℝ) + 1) ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
    rw [abs_tail h hn ha, ← max_tail h hc hn ha]
    exact measure_mono fun ω (hω : a ≤ _) =>
      ((le_maxTo_iff_first (hc ω) (h.zero ω) ha).1 hω).trans_lt ENNReal.coe_lt_top
  have h2 : ∀ᵐ ω ∂P, ω ∈ {ω | first {a} 0 (fun s => B s ω) < ∞} :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt mτ measurable_const)).2 h1
  filter_upwards [h2] with ω hω
  exact ⟨_, (first_mem isClosed_singleton (hc ω) hω).2⟩

/-- Almost surely all real numbers are reached: it is enough to reach all integers. -/
theorem reaches_all (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) :
    ∀ᵐ ω ∂P, ∀ x, ∃ t, B t ω = x := by
  have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t, B t ω = n + 1 :=
    ae_all_iff.2 fun n => reaches h hc (by positivity)
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ t, -B t ω = n + 1 :=
    ae_all_iff.2 fun n => reaches (neg h) (fun ω => (hc ω).neg) (by positivity)
  filter_upwards [h1, h2] with ω h3 h4 x
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  obtain ⟨s, hs⟩ := h3 n
  obtain ⟨r, hr⟩ := h4 n
  obtain ⟨h5, h6⟩ := abs_le.1 hn
  exact mem_range_of_exists_le_of_exists_ge (hc ω) ⟨r, by linarith⟩ ⟨s, by linarith⟩

/-- `prob.brownian.reflection.proof`. -/
theorem reflection (h : IsBrownian B P) :
    (∀ᵐ ω ∂P, ∀ t, IsGreatest ((fun s => B s ω) '' Iic t) (maxTo (fun s => B s ω) t)) ∧
    (∀ t : ℝ≥0, 0 < t → ∀ a : ℝ, 0 < a →
      (∀ b ≤ a, P {ω | a ≤ maxTo (fun s => B s ω) t ∧ B t ω ≤ b} = P {ω | 2 * a - b ≤ B t ω}) ∧
      P {ω | a ≤ maxTo (fun s => B s ω) t} = 2 * P {ω | a ≤ B t ω} ∧
      2 * P {ω | a ≤ B t ω} = P {ω | a ≤ |B t ω|}) ∧
    ∀ᵐ ω ∂P, ∀ x, ∃ t, B t ω = x := by
  -- Change `B` on a set of probability `0` such that all paths are continuous.
  obtain ⟨B', h', hc, e⟩ := exists_continuous h
  refine ⟨?_, fun t ht a ha => ⟨fun b hb => ?_, ?_, (abs_tail h ht ha).symm⟩, ?_⟩
  · filter_upwards [h.continuous] with ω hω t
    exact isGreatest_maxTo hω t
  · refine (measure_congr ?_).trans ((step1 h' hc ht ha hb).trans (measure_congr ?_)) <;>
    · filter_upwards [e] with ω hω
      simp only [hω]
  · refine (measure_congr ?_).trans ((max_tail h' hc ht ha).trans
      (congrArg _ (measure_congr ?_))) <;>
    · filter_upwards [e] with ω hω
      simp only [hω]
  · filter_upwards [e, reaches_all h' hc] with ω h1 h2
    simpa only [h1] using h2

end Arche.Lessons.Brownian.Reflection
