import Arche.Lessons.Brownian.Reflection
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Instances.CantorSet

/-! The zeros of Brownian motion: `prob.brownian.zeros.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Zeros
open Shared StoppingTimes Restart Markov Reflection Arche.Lessons.Brownian.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- `Z`, the set of the zeros of a path. -/
def zeros (f : ℝ≥0 → ℝ) : Set ℝ≥0 := {t | f t = 0}

theorem isClosed_zeros {f : ℝ≥0 → ℝ} (hf : Continuous f) : IsClosed (zeros f) :=
  isClosed_singleton.preimage hf

/-! ### Step 1 -/

/-- The expected Lebesgue measure of `Z`, as a subset of `ℝ`, is `∫ P(B_t = 0) dt = 0`. -/
theorem measure_zeros (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) :
    ∀ᵐ ω ∂P, volume ((↑) '' (zeros fun t => B t ω) : Set ℝ) = 0 := by
  have := h.isProbabilityMeasure
  have mu : Measurable fun p : ℝ × Ω => B p.1.toNNReal p.2 :=
    (measurable_uncurry_of_continuous_of_measurable (u := B) hc h.measurable).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let S : Set (ℝ × Ω) := {p | 0 ≤ p.1 ∧ B p.1.toNNReal p.2 = 0}
  have mS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter (mu (measurableSet_singleton 0))
  have e1 : ((volume : Measure ℝ).prod P) S = 0 := by
    rw [Measure.prod_apply mS, lintegral_eq_zero_iff (measurable_measure_prodMk_left mS)]
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))
    filter_upwards [h0] with t ht
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    rcases lt_or_gt_of_ne ht with h1 | h1
    · exact ae_of_all _ fun ω h2 => h1.not_ge h2.1
    · filter_upwards [null_point h (Real.toNNReal_pos.2 h1) 0] with ω h2 h3
      exact h2 h3.2
  rw [Measure.prod_apply_symm mS, lintegral_eq_zero_iff (measurable_measure_prodMk_right mS)] at e1
  filter_upwards [e1] with ω hω
  refine measure_mono_null ?_ hω
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t.coe_nonneg, by simpa [zeros] using ht⟩

/-- After each integer time `k` the path reaches `0` again. -/
theorem unbounded (h : IsBrownian B P) : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ t : ℝ≥0, k ≤ t ∧ B t ω = 0 := by
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [(reflection (Scaling.shift h k)).2.2] with ω hω
  obtain ⟨t, ht⟩ := hω (-B k ω)
  exact ⟨k + t, le_add_of_nonneg_right zero_le, by linarith⟩

/-! ### Step 2 -/

/-- `τ_q`, the first zero that is at least `q`. -/
noncomputable def next (B : ℝ≥0 → Ω → ℝ) (q : ℝ≥0) (ω : Ω) : ℝ≥0∞ := first {0} q fun t => B t ω

/-- After `τ_q` there are zeros at once. -/
theorem zeros_after (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (q : ℝ≥0) :
    ∀ᵐ ω ∂P, next B q ω < ∞ ∧ ∀ ε : ℝ≥0, 0 < ε →
      ∃ t, (next B q ω).toNNReal < t ∧ t < (next B q ω).toNNReal + ε ∧ B t ω = 0 := by
  have hf : ∀ᵐ ω ∂P, next B q ω < ∞ := by
    filter_upwards [unbounded h] with ω hω
    obtain ⟨k, hk⟩ := exists_nat_ge q
    obtain ⟨t, h1, h2⟩ := hω k
    exact (first_le (hk.trans h1) (mem_singleton_iff.2 h2)).trans_lt ENNReal.coe_lt_top
  have hτ : IsStoppingTime B (next B q) := isStoppingTime_first hc isClosed_singleton q
  have hW := (restart h hc hτ hf).1
  filter_upwards [hf, signs hW (continuous_after hc _)] with ω h1 h2
  refine ⟨h1, fun ε hε => ?_⟩
  have h0 : B (next B q ω).toNNReal ω = 0 := (first_mem isClosed_singleton (hc ω) h1).2
  have cW := continuous_after hc (next B q) ω
  obtain ⟨⟨s, s1, s2, s3⟩, r, r1, r2, r3⟩ := h2 ε hε
  obtain ⟨t, t1, t2⟩ := isPreconnected_Ioo.intermediate_value (⟨r1, r2⟩ : r ∈ Ioo 0 ε) ⟨s1, s2⟩
    cW.continuousOn ⟨r3.le, s3.le⟩
  refine ⟨(next B q ω).toNNReal + t, lt_add_of_pos_right _ t1.1, by gcongr; exact t1.2, ?_⟩
  simpa [after, h0] using t2

/-- No zero is isolated, if the claim of `zeros_after` holds for all rational `q`. -/
theorem not_isolated {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (h : ∀ q : ℚ, first {0} (Real.toNNReal q) f < ∞ ∧ ∀ ε : ℝ≥0, 0 < ε →
      ∃ t, (first {0} (Real.toNNReal q) f).toNNReal < t ∧
        t < (first {0} (Real.toNNReal q) f).toNNReal + ε ∧ f t = 0) :
    ∀ t ∈ zeros f, AccPt t (𝓟 (zeros f)) := by
  intro t ht
  rw [accPt_iff_nhds]
  intro U hU
  by_cases hq : ∃ q : ℚ, (first {0} (Real.toNNReal q) f).toNNReal = t
  · -- `t` is one of the `τ_q`
    obtain ⟨q, rfl⟩ := hq
    obtain ⟨u, h1, h2⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one _)).1
      (mem_nhdsWithin_of_mem_nhds hU)
    obtain ⟨s, s1, s2, s3⟩ := (h q).2 (u - (first {0} (Real.toNNReal q) f).toNNReal)
      (tsub_pos_of_lt h1)
    rw [add_tsub_cancel_of_le (le_of_lt h1)] at s2
    exact ⟨s, ⟨h2 ⟨s1.le, s2⟩, s3⟩, s1.ne'⟩
  · -- otherwise `t > 0`, and `q ≤ τ_q < t` for all rational `q < t`
    have ht0 : 0 < t := by
      refine pos_iff_ne_zero.2 fun h0 => hq ⟨0, ?_⟩
      have : first {0} (Real.toNNReal ((0 : ℚ) : ℝ)) f ≤ (0 : ℝ≥0) :=
        first_le (by simp) (h0 ▸ ht)
      rw [h0]
      exact le_antisymm (toNNReal_le this) zero_le
    obtain ⟨l, h1, h2⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' ht0).1 (mem_nhdsWithin_of_mem_nhds hU)
    obtain ⟨q, -, q1, q2⟩ := NNReal.lt_iff_exists_rat_btwn l t |>.1 h1
    have h3 := first_mem isClosed_singleton hf (h q).1
    have h4 : (first {0} (Real.toNNReal q) f).toNNReal ≤ t := toNNReal_le (first_le q2.le ht)
    exact ⟨_, ⟨h2 ⟨q1.trans_le h3.1, h4⟩, h3.2⟩, fun e => hq ⟨q, e⟩⟩

/-- A nonempty closed set without isolated points is uncountable. -/
theorem uncountable {Z : Set ℝ≥0} (hZ : IsClosed Z) (h0 : Z.Nonempty)
    (h : ∀ t ∈ Z, AccPt t (𝓟 Z)) : ¬ Z.Countable := by
  obtain ⟨g, h1, -, h2⟩ := Perfect.exists_nat_bool_injection ⟨hZ, h⟩ h0
  intro hc
  have := (hc.mono h1).preimage_of_injOn h2.injOn
  rw [preimage_range, countable_univ_iff] at this
  obtain ⟨u, hu⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hu fun k => !(u k k)
  simpa using congrFun hn n

/-- `prob.brownian.zeros.proof`. -/
theorem zeros_of_brownian (h : IsBrownian B P) : ∀ᵐ ω ∂P,
    IsClosed (zeros fun t => B t ω) ∧ ¬ BddAbove (zeros fun t => B t ω) ∧
    volume ((↑) '' (zeros fun t => B t ω) : Set ℝ) = 0 ∧
    (∀ t ∈ zeros fun t => B t ω, AccPt t (𝓟 (zeros fun t => B t ω))) ∧
    ¬ (zeros fun t => B t ω).Countable := by
  -- Change `B` on a set of probability `0` such that all paths are continuous.
  obtain ⟨B', h', hc, e⟩ := exists_continuous h
  have h2 : ∀ᵐ ω ∂P, ∀ q : ℚ, _ := ae_all_iff.2 fun q : ℚ => zeros_after h' hc (Real.toNNReal q)
  filter_upwards [e, h.continuous, unbounded h, measure_zeros h' hc, h2] with ω h1 h3 h4 h5 h6
  have e' : (fun t => B' t ω) = fun t => B t ω := funext h1
  rw [e'] at h5
  have h7 : ∀ t ∈ zeros fun t => B t ω, AccPt t (𝓟 (zeros fun t => B t ω)) := by
    rw [← e']
    exact not_isolated (hc ω) h6
  refine ⟨isClosed_zeros h3, ?_, h5, h7, uncountable (isClosed_zeros h3) ⟨0, h.zero ω⟩ h7⟩
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt C
  obtain ⟨t, t1, t2⟩ := h4 k
  exact (hk.trans_le t1).not_ge (hC t2)

end Arche.Lessons.Brownian.Zeros
