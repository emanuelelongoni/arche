import Arche.Lessons.Brownian.Stopping

/-! The place and the mean time at which Brownian motion leaves an interval:
`prob.brownian.exit.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Exit
open Shared StoppingTimes Markov Reflection Stopping Arche.Lessons.Brownian.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {a b : ℝ}

/-- The first time at which `f` is `-a` or `b`. -/
noncomputable def exitTime (a b : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ := first {-a, b} 0 f

theorem isClosed_pair : IsClosed ({-a, b} : Set ℝ) := (Set.toFinite _).isClosed

/-- Up to the time `τ` the path is in `[-a, b]`. -/
theorem bounded {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) (ha : 0 < a) (hb : 0 < b) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ exitTime a b f) : -a ≤ f s ∧ f s ≤ b := by
  constructor
  · by_contra! h
    obtain ⟨r, -, h1, h2⟩ := exists_eq hf.neg (zero_le : 0 ≤ s) (a := a)
      (by simp only [Pi.neg_apply, h0]; linarith) (by simp only [Pi.neg_apply]; linarith)
    have h3 : f r = -a := by simp only [Pi.neg_apply] at h2; linarith
    have h4 : exitTime a b f ≤ r := first_le zero_le (by simp [h3])
    have h5 : s ≤ r := by exact_mod_cast hs.trans h4
    rw [le_antisymm h1 h5] at h3
    linarith
  · by_contra! h
    obtain ⟨r, -, h1, h2⟩ := exists_eq hf (zero_le : 0 ≤ s) (a := b) (by linarith) h.le
    have h4 : exitTime a b f ≤ r := first_le zero_le (by simp [h2])
    have h5 : s ≤ r := by exact_mod_cast hs.trans h4
    rw [le_antisymm h1 h5] at h2
    linarith

/-- `σ = min(τ, T)`, for `T = n`. -/
noncomputable def cut (a b : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  min (exitTime a b fun s => B s ω) (n : ℝ≥0)

omit [MeasurableSpace Ω] in
theorem tendsto_cut (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Tendsto (fun n => cut a b B n ω) atTop (𝓝 (exitTime a b fun s => B s ω)) := by
  have := (tendsto_const_nhds (x := exitTime a b fun s => B s ω) (f := atTop)).min
    ENNReal.tendsto_nat_nhds_top
  simpa [cut] using this

omit [MeasurableSpace Ω] in
theorem monotone_cut (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone fun n => cut a b B n ω :=
  fun _ _ h => min_le_min_left _ (by exact_mod_cast h)

/-- The claims for a motion with continuous paths. -/
theorem exit_continuous (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (ha : 0 < a)
    (hb : 0 < b) (hf : ∀ᵐ ω ∂P, exitTime a b (fun s => B s ω) < ∞) :
    P {ω | B (exitTime a b fun s => B s ω).toNNReal ω = b} = ENNReal.ofReal (a / (a + b)) ∧
      ∫⁻ ω, exitTime a b (fun s => B s ω) ∂P = ENNReal.ofReal (a * b) := by
  have := h.isProbabilityMeasure
  let τ (ω : Ω) : ℝ≥0∞ := exitTime a b fun s => B s ω
  have hτ : IsStoppingTime B τ := isStoppingTime_first hc isClosed_pair 0
  have mτ := hτ.measurable h.measurable
  let σ (n : ℕ) (ω : Ω) : ℝ≥0∞ := cut a b B n ω
  have hσ (n : ℕ) : IsStoppingTime B (σ n) := hτ.min (isStoppingTime_const _)
  have mσ (n : ℕ) := (hσ n).measurable h.measurable
  have hσT (n : ℕ) (ω : Ω) : σ n ω ≤ (n : ℝ≥0) := min_le_right _ _
  have fσ (n : ℕ) (ω : Ω) : σ n ω < ∞ := (hσT n ω).trans_lt ENNReal.coe_lt_top
  have mB (n : ℕ) : Measurable fun ω => B (σ n ω).toNNReal ω :=
    measurable_eval h.measurable hc (mσ n).ennreal_toNNReal
  have mBτ : Measurable fun ω => B (τ ω).toNNReal ω :=
    measurable_eval h.measurable hc mτ.ennreal_toNNReal
  have bd (n : ℕ) (ω : Ω) : -a ≤ B (σ n ω).toNNReal ω ∧ B (σ n ω).toNNReal ω ≤ b := by
    refine bounded (hc ω) (h.zero ω) ha hb ?_
    rw [ENNReal.coe_toNNReal (fσ n ω).ne]
    exact min_le_left _ _
  have bd' (n : ℕ) (ω : Ω) : |B (σ n ω).toNNReal ω| ≤ max a b :=
    abs_le.2 ⟨by linarith [(bd n ω).1, le_max_left a b], (bd n ω).2.trans (le_max_right a b)⟩
  have lim : ∀ᵐ ω ∂P, Tendsto (fun n => B (σ n ω).toNNReal ω) atTop (𝓝 (B (τ ω).toNNReal ω)) := by
    filter_upwards [hf] with ω hω
    exact ((hc ω).tendsto _).comp ((ENNReal.tendsto_toNNReal hω.ne).comp (tendsto_cut B ω))
  obtain ⟨st, ex⟩ := stopping P
  obtain ⟨⟨m1, i1⟩, m2, i2⟩ := ex B h
  -- the event `E = {B_τ = b}` and its probability `x`
  let E : Set Ω := {ω | B (τ ω).toNNReal ω = b}
  have mE : MeasurableSet E := mBτ (measurableSet_singleton b)
  have onE : ∀ᵐ ω ∂P, ω ∉ E → B (τ ω).toNNReal ω = -a := by
    filter_upwards [hf] with ω hω h1
    rcases (first_mem isClosed_pair (hc ω) hω).2 with h2 | h2
    · exact h2
    · exact (h1 h2).elim
  have split (F : ℝ → ℝ) : ∫ ω, F (B (τ ω).toNNReal ω) ∂P = P.real E * F b + (1 - P.real E) * F (-a) := by
    have e : (fun ω => F (B (τ ω).toNNReal ω)) =ᵐ[P]
        fun ω => E.indicator (fun _ => F b) ω + Eᶜ.indicator (fun _ => F (-a)) ω := by
      filter_upwards [onE] with ω h1
      by_cases h2 : ω ∈ E
      · have h3 : B (τ ω).toNNReal ω = b := h2
        simp [h2, h3]
      · simp [h2, h1 h2]
    rw [integral_congr_ae e, integral_add ((integrable_const _).indicator mE)
      ((integrable_const _).indicator mE.compl), integral_indicator_const _ mE,
      integral_indicator_const _ mE.compl, probReal_compl_eq_one_sub mE, smul_eq_mul, smul_eq_mul]
  -- Step 1
  have s1 (n : ℕ) : ∫ ω, B (σ n ω).toNNReal ω ∂P = 0 := by
    have := (st B B h.measurable m1 (σ n) n (hσ n) (hσT n) (i1 n)).2
    simpa [h.zero] using this
  have s2 : ∫ ω, B (τ ω).toNNReal ω ∂P = 0 :=
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ => max a b)
      (fun n => (mB n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (bd' n)) lim) ((tendsto_congr s1).2 tendsto_const_nhds)
  have hx : P.real E = a / (a + b) := by
    have := split id
    simp only [id] at this
    rw [s2] at this
    rw [eq_div_iff (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · rw [← hx, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- Step 2
  have hσ0 (n : ℕ) (ω : Ω) : (σ n ω).toReal ≤ n := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top (hσT n ω)
    simpa using this
  have iσ (n : ℕ) : Integrable (fun ω => (σ n ω).toReal) P :=
    .of_bound (mσ n).ennreal_toReal.aestronglyMeasurable n (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hσ0 n ω)
  have bsq (n : ℕ) (ω : Ω) : ‖B (σ n ω).toNNReal ω ^ 2‖ ≤ max a b ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd' n ω) 2
  have s3 (n : ℕ) : ∫ ω, (σ n ω).toReal ∂P = ∫ ω, B (σ n ω).toNNReal ω ^ 2 ∂P := by
    have h1 := (st B _ h.measurable m2 (σ n) n (hσ n) (hσT n) (i2 n)).2
    have h2 : Integrable (fun ω => B (σ n ω).toNNReal ω ^ 2) P :=
      .of_bound ((mB n).pow_const 2).aestronglyMeasurable _ (ae_of_all _ (bsq n))
    have h3 := integral_sub h2 (iσ n)
    have h4 : ∫ ω, B (σ n ω).toNNReal ω ^ 2 - (σ n ω).toReal ∂P = 0 := by
      refine Eq.trans h1 ?_
      simp [h.zero]
    rw [h4] at h3
    linarith
  have s4 : Tendsto (fun n => ∫ ω, B (σ n ω).toNNReal ω ^ 2 ∂P) atTop (𝓝 (a * b)) := by
    have h1 := split fun x => x ^ 2
    rw [hx, show a / (a + b) * b ^ 2 + (1 - a / (a + b)) * (-a) ^ 2 = a * b by
      field_simp; ring] at h1
    rw [← h1]
    exact tendsto_integral_of_dominated_convergence (fun _ => max a b ^ 2)
      (fun n => ((mB n).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (bsq n)) (by filter_upwards [lim] with ω hω using hω.pow 2)
  have s5 (n : ℕ) : ∫⁻ ω, σ n ω ∂P = ENNReal.ofReal (∫ ω, B (σ n ω).toNNReal ω ^ 2 ∂P) := by
    rw [← s3, ofReal_integral_eq_lintegral_ofReal (iσ n) (ae_of_all _ fun ω => ENNReal.toReal_nonneg)]
    exact lintegral_congr fun ω => (ENNReal.ofReal_toReal (fσ n ω).ne).symm
  have s6 : Tendsto (fun n => ∫⁻ ω, σ n ω ∂P) atTop (𝓝 (∫⁻ ω, τ ω ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (mσ n).aemeasurable)
      (ae_of_all _ (monotone_cut B)) (ae_of_all _ (tendsto_cut B))
  exact tendsto_nhds_unique s6 ((tendsto_congr s5).2 ((ENNReal.continuous_ofReal.tendsto _).comp s4))

/-- `prob.brownian.exit.proof`. -/
theorem exit (h : IsBrownian B P) (ha : 0 < a) (hb : 0 < b) :
    (∀ᵐ ω ∂P, exitTime a b (fun s => B s ω) < ∞) ∧
    P {ω | B (exitTime a b fun s => B s ω).toNNReal ω = b} = ENNReal.ofReal (a / (a + b)) ∧
    AEMeasurable (fun ω => exitTime a b fun s => B s ω) P ∧
    ∫⁻ ω, exitTime a b (fun s => B s ω) ∂P = ENNReal.ofReal (a * b) := by
  have hf : ∀ {B : ℝ≥0 → Ω → ℝ}, IsBrownian B P →
      ∀ᵐ ω ∂P, exitTime a b (fun s => B s ω) < ∞ := fun {B} h => by
    filter_upwards [(reflection h).2.2] with ω hω
    obtain ⟨t, ht⟩ := hω b
    have h1 : exitTime a b (fun s => B s ω) ≤ t := first_le zero_le (.inr ht)
    exact h1.trans_lt ENNReal.coe_lt_top
  -- Change `B` on a set of probability `0` such that all paths are continuous.
  obtain ⟨B', h', hc, e⟩ := exists_continuous h
  obtain ⟨h1, h2⟩ := exit_continuous h' hc ha hb (hf h')
  have e1 : ∀ᵐ ω ∂P, exitTime a b (fun s => B' s ω) = exitTime a b fun s => B s ω := by
    filter_upwards [e] with ω hω
    simp only [hω]
  refine ⟨hf h, h1 ▸ measure_congr ?_, ⟨_, (isStoppingTime_first hc isClosed_pair 0).measurable
    h'.measurable, e1.mono fun _ h => h.symm⟩, h2 ▸ lintegral_congr_ae (e1.mono fun _ h => h.symm)⟩
  filter_upwards [e] with ω hω
  simp only [hω]

end Arche.Lessons.Brownian.Exit
