import Arche.Lessons.Brownian.Vector

/-! A new start at a random time: `prob.brownian.markov.proof`. Steps 1 to 3 are in `Restart.lean`,
the fixed times and Brownian motion in `ℝⁿ` in `Vector.lean`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Markov
open GaussianVectors Shared StoppingTimes Restart Arche.Lessons.Brownian.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem continuous_after {E : Type*} [NormedAddCommGroup E] {B : ℝ≥0 → Ω → E}
    (hc : ∀ ω, Continuous fun t => B t ω) (τ : Ω → ℝ≥0∞) (ω : Ω) :
    Continuous fun t => after B τ t ω :=
  ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const

/-- Part (a) on the line. -/
theorem restart (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime B τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) : IsBrownian (after B τ) P ∧
      Indep (pastAt hτ) (MeasurableSpace.comap (fun ω t => after B τ t ω) inferInstance) P := by
  have := h.isProbabilityMeasure
  have r := restarts h hc
  exact ⟨of_law h (r.measurable_after (hτ.measurable h.measurable)) (fun ω => by simp [after])
    (ae_of_all _ (continuous_after hc τ)) (r.law_after hτ hf), r.indep_after hτ hf⟩

/-- Part (a) in `ℝⁿ`. -/
theorem restart_vector {ι : Type*} [Fintype ι] {B : ℝ≥0 → Ω → ι → ℝ} (h : IsBrownianIn B P)
    (hc : ∀ ω, Continuous fun t => B t ω) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime B τ)
    (hf : ∀ᵐ ω ∂P, τ ω < ∞) : IsBrownianIn (after B τ) P ∧
      Indep (pastAt hτ) (MeasurableSpace.comap (fun ω t => after B τ t ω) inferInstance) P := by
  have := h.isProbabilityMeasure
  have r := h.restarts hc
  exact ⟨h.of_law (r.measurable_after (hτ.measurable h.measurable)) (fun ω => by simp [after])
    (ae_of_all _ (continuous_after hc τ)) (r.law_after hτ hf), r.indep_after hτ hf⟩

/-! ### Step 4: positive and negative values -/

/-- `-B` is a Brownian motion. -/
theorem neg (h : IsBrownian B P) : IsBrownian (fun t ω => -B t ω) P := by
  simpa using Scaling.scale h (c := -1) (by norm_num)

theorem gaussian_pos {v : ℝ≥0} (hv : v ≠ 0) : gaussianReal 0 v (Ioi 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 : gaussianReal 0 v (Iio 0) = gaussianReal 0 v (Ioi 0) := by
    have := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at this
    conv_rhs => rw [← this, Measure.map_apply measurable_neg measurableSet_Ioi]
    simp
  have h2 := measure_add_measure_compl (μ := gaussianReal 0 v) (measurableSet_Ioi (a := (0 : ℝ)))
  rw [compl_Ioi, measure_univ, ← measure_congr Iio_ae_eq_Iic, h1, ← two_mul] at h2
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, h2]

/-- The event that `B` takes positive values in `(0, 1/(m+1))`. -/
def positive (B : ℝ≥0 → Ω → ℝ) (m : ℕ) : Set Ω := {ω | ∃ t : ℝ≥0, 0 < t ∧ t < 1 / (m + 1) ∧ 0 < B t ω}

omit [MeasurableSpace Ω] in
/-- As the paths are continuous, countably many times are enough. -/
theorem measurableSet_positive (hc : ∀ ω, Continuous fun t => B t ω) {m : ℕ} {t : ℝ≥0}
    (ht : 1 / (m + 1) ≤ t) : MeasurableSet[past B t] (positive B m) := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e : positive B m = ⋃ d ∈ D, ⋃ _ : 0 < d ∧ d < 1 / (m + 1), B d ⁻¹' Ioi 0 := by
    ext ω
    simp only [positive, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Ioi, exists_prop]
    refine ⟨fun ⟨s, h1, h2, h3⟩ => ?_, fun ⟨d, _, ⟨h1, h2⟩, h3⟩ => ⟨d, h1, h2, h3⟩⟩
    obtain ⟨d, h4, ⟨h5, h6⟩, h7⟩ := hd.exists_mem_open
      ((isOpen_Ioo (a := (0 : ℝ≥0)) (b := 1 / (m + 1))).inter (isOpen_Ioi (a := (0 : ℝ)) |>.preimage (hc ω)))
      ⟨s, ⟨h1, h2⟩, h3⟩
    exact ⟨d, h4, ⟨h5, h6⟩, h7⟩
  rw [e]
  exact .biUnion hD fun d _ => .iUnion fun hd =>
    measurable_past (hd.2.le.trans ht) measurableSet_Ioi

omit [MeasurableSpace Ω] in
theorem positive_anti : Antitone (positive B) := fun m n hmn ω ⟨t, h1, h2, h3⟩ =>
  ⟨t, h1, h2.trans_le (one_div_le_one_div_of_le (by positivity) (by gcongr)), h3⟩

theorem positive_values (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ 0 < B t ω := by
  have := h.isProbabilityMeasure
  have lim : ∀ ε : ℝ≥0, 0 < ε → ∃ m : ℕ, 1 / ((m : ℝ≥0) + 1) < ε := fun ε hε =>
    exists_nat_one_div_lt hε
  have hm (m : ℕ) : MeasurableSet (positive B m) :=
    past_le h.measurable _ _ (measurableSet_positive hc le_rfl)
  -- the event lies in all `F_t`
  have h1 : ∀ t : ℝ≥0, 0 < t → MeasurableSet[past B t] (⋂ m, positive B m) := fun t ht => by
    obtain ⟨M, hM⟩ := lim t ht
    have : ⋂ m, positive B m = ⋂ m, positive B (M + m) :=
      (positive_anti.iInter_nat_add M).symm.trans (by simp_rw [add_comm])
    rw [this]
    refine .iInter fun m => measurableSet_positive hc (le_trans ?_ hM.le)
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; gcongr; simp)
  -- it has at least the probability `1/2`
  have h2 : 1 / 2 ≤ P (⋂ m, positive B m) := by
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun m => (hm m).nullMeasurableSet)
      positive_anti ⟨0, measure_ne_top _ _⟩) fun m => ?_
    have ht : (0 : ℝ≥0) < 1 / (m + 1) / 2 := by positivity
    calc (1 / 2 : ℝ≥0∞) = P (B (1 / (m + 1) / 2) ⁻¹' Ioi 0) := by
          rw [← Measure.map_apply (h.measurable _) measurableSet_Ioi, h.law_pos ht, gaussian_pos ht.ne']
      _ ≤ _ := measure_mono fun ω hω =>
          show ∃ t, _ from ⟨_, ht, NNReal.half_lt_self (by positivity), hω⟩
  have h3 : P (⋂ m, positive B m) = 1 := ((restarts h hc).zero_one h1).resolve_left fun h0 => by
    rw [h0] at h2; simp at h2
  have h4 : ∀ᵐ ω ∂P, ω ∈ ⋂ m, positive B m :=
    (mem_ae_iff_prob_eq_one (.iInter hm)).2 h3
  filter_upwards [h4] with ω hω ε hε
  obtain ⟨m, h5⟩ := lim ε hε
  obtain ⟨t, h6, h7, h8⟩ := mem_iInter.1 hω m
  exact ⟨t, h6, h7.trans h5, h8⟩

/-- Part (c). -/
theorem signs (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ t, 0 < t ∧ t < ε ∧ 0 < B t ω) ∧ ∃ t, 0 < t ∧ t < ε ∧ B t ω < 0 := by
  filter_upwards [positive_values h hc, positive_values (neg h) fun ω => (hc ω).neg] with ω h1 h2 ε hε
  exact ⟨h1 ε hε, by simpa using h2 ε hε⟩

/-- `prob.brownian.markov.proof`. -/
theorem markov {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ} (h : IsBrownianIn B P)
    (hc : ∀ ω, Continuous fun t => B t ω) :
    (∀ (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime B τ), (∀ᵐ ω ∂P, τ ω < ∞) →
      IsBrownianIn (fun t ω => B ((τ ω).toNNReal + t) ω - B (τ ω).toNNReal ω) P ∧
      Indep (pastAt hτ) (MeasurableSpace.comap
        (fun ω t => B ((τ ω).toNNReal + t) ω - B (τ ω).toNNReal ω) inferInstance) P) ∧
    (∀ A : Set Ω, (∀ t : ℝ≥0, 0 < t → MeasurableSet[past B t] A) → P A = 0 ∨ P A = 1) ∧
    ∀ hn : n = 1, ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ t, 0 < t ∧ t < ε ∧ 0 < B t ω ⟨0, hn ▸ one_pos⟩) ∧
        ∃ t, 0 < t ∧ t < ε ∧ B t ω ⟨0, hn ▸ one_pos⟩ < 0 :=
  have := h.isProbabilityMeasure
  ⟨fun _ hτ hf => restart_vector h hc hτ hf, fun _ hA => (h.restarts hc).zero_one hA,
    fun _ => signs (h.coord _) fun ω => (continuous_apply _).comp (hc ω)⟩

end Arche.Lessons.Brownian.Markov
