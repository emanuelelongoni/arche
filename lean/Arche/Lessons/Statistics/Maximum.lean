import Arche.Lessons.Statistics.Affinity

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Statistics.Maximum
open SharedB

variable {Ω S Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype Θ] [LinearOrder Θ]

/-- The likelihood of `θ` after the first `n` observations. -/
def lik (p : Θ → S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (θ : Θ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range n, p θ (X i ω)

/-- The parameters at which the likelihood has its greatest value. -/
def best (p : Θ → S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Finset Θ :=
  {θ | ∀ η, lik p X n η ω ≤ lik p X n θ ω}

omit [MeasurableSpace Ω] [MeasurableSpace S] [LinearOrder Θ] in
lemma best_nonempty [Nonempty Θ] (p : Θ → S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) :
    (best p X n ω).Nonempty := by
  obtain ⟨θ, _, h⟩ := Finset.exists_max_image Finset.univ (fun θ => lik p X n θ ω)
    Finset.univ_nonempty
  exact ⟨θ, by simpa [best] using h⟩

/-- The maximum likelihood estimator: the first parameter with the greatest likelihood. -/
def mle [Nonempty Θ] (p : Θ → S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : Θ :=
  (best p X n ω).min' (best_nonempty p X n ω)

omit [MeasurableSpace Ω] [MeasurableSpace S] in
lemma mle_spec [Nonempty Θ] (p : Θ → S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) (θ : Θ) :
    lik p X n θ ω ≤ lik p X n (mle p X n ω) ω := by
  have h := Finset.min'_mem _ (best_nonempty p X n ω)
  simp only [best, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h θ

omit [MeasurableSpace Ω] [MeasurableSpace S] in
lemma mle_iff [Nonempty Θ] (p : Θ → S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) (θ : Θ) :
    mle p X n ω = θ ↔ θ ∈ best p X n ω ∧ ∀ η, η < θ → η ∉ best p X n ω := by
  constructor
  · rintro rfl
    exact ⟨Finset.min'_mem _ _, fun η h k => h.not_ge (Finset.min'_le _ _ k)⟩
  · rintro ⟨a, b⟩
    apply le_antisymm (Finset.min'_le _ _ a)
    by_contra h
    exact b _ (not_le.mp h) (Finset.min'_mem _ _)

variable {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [SigmaFinite μ]
  {L : Θ → Measure S} [∀ θ, IsProbabilityMeasure (L θ)] {p : Θ → S → ℝ}
  {X : ℕ → Ω → S} {θ₀ : Θ}

omit [IsProbabilityMeasure P] [SigmaFinite μ] [∀ θ, IsProbabilityMeasure (L θ)] in
/-- The estimator is measurable, because it is decided by finitely many comparisons. -/
lemma mle_measurable [Nonempty Θ] (hp : ∀ θ, Density μ (L θ) (p θ)) (hX : Sample P (L θ₀) X)
    (n : ℕ) (θ : Θ) : MeasurableSet {ω | mle p X n ω = θ} := by
  have m (θ : Θ) : Measurable (lik p X n θ) :=
    Finset.measurable_fun_prod _ fun i _ => (hp θ).meas.comp (hX.meas i)
  have b (θ : Θ) : MeasurableSet {ω | θ ∈ best p X n ω} := by
    simp only [best, Finset.mem_filter, Finset.mem_univ, true_and, Set.ofPred_forall]
    exact MeasurableSet.iInter fun η => measurableSet_le (m η) (m θ)
  simp only [mle_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (b θ).inter (MeasurableSet.iInter fun η => MeasurableSet.iInter fun _ => (b η).compl)

omit [MeasurableSpace Ω] [MeasurableSpace S] [Fintype Θ] [LinearOrder Θ] in
/-- The quotient of the likelihoods. -/
lemma duel {ω : Ω} (θ : Θ) (n : ℕ) :
    ratio (p θ₀) (p θ) X n ω = lik p X n θ ω / lik p X n θ₀ ω := Finset.prod_div_distrib _ _

/-- Step 1. A wrong estimate loses one of finitely many duels. -/
lemma error [Nonempty Θ] (hp : ∀ θ, Density μ (L θ) (p θ)) (hX : Sample P (L θ₀) X) (n : ℕ) :
    P.real {ω | mle p X n ω ≠ θ₀} ≤
      ∑ θ ∈ Finset.univ.erase θ₀, affinity μ (p θ₀) (p θ) ^ n := by
  have sub : {ω | mle p X n ω ≠ θ₀} ≤ᵐ[P]
      ⋃ θ ∈ Finset.univ.erase θ₀, {ω | 1 ≤ ratio (p θ₀) (p θ) X n ω} := by
    filter_upwards [(Affinity.affinity_bounds (hp θ₀) (hp θ₀) hX).2.1] with ω pos h
    apply Set.mem_iUnion₂.mpr
    refine ⟨mle p X n ω, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, ?_⟩
    change 1 ≤ ratio (p θ₀) (p (mle p X n ω)) X n ω
    rw [duel, one_le_div (show 0 < lik p X n θ₀ ω from Finset.prod_pos fun i _ => pos i)]
    exact mle_spec p X n ω θ₀
  calc P.real {ω | mle p X n ω ≠ θ₀}
      ≤ P.real (⋃ θ ∈ Finset.univ.erase θ₀, {ω | 1 ≤ ratio (p θ₀) (p θ) X n ω}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    _ ≤ ∑ θ ∈ Finset.univ.erase θ₀, P.real {ω | 1 ≤ ratio (p θ₀) (p θ) X n ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun θ _ => by
        simpa using (Affinity.affinity_bounds (hp θ₀) (hp θ) hX).2.2.2.1 n 1 one_pos

/-- Step 2. From some time on the true parameter wins all duels. -/
lemma eventually_first (hp : ∀ θ, Density μ (L θ) (p θ))
    (ne : ∀ θ, θ ≠ θ₀ → L θ ≠ L θ₀) (hX : Sample P (L θ₀) X) :
    ∀ᵐ ω ∂P, ∃ n₀, ∀ n, n₀ ≤ n → ∀ θ, θ ≠ θ₀ → lik p X n θ ω < lik p X n θ₀ ω := by
  have all : ∀ᵐ ω ∂P, ∀ θ, θ ≠ θ₀ →
      Tendsto (fun n => ratio (p θ₀) (p θ) X n ω) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro θ
    by_cases h : θ = θ₀
    · exact Eventually.of_forall fun _ k => (k h).elim
    · filter_upwards [(Affinity.affinity_bounds (hp θ₀) (hp θ) hX).2.2.2.2 (ne θ h).symm] with ω k _
      exact k
  filter_upwards [all, (Affinity.affinity_bounds (hp θ₀) (hp θ₀) hX).2.1] with ω h pos
  have ev : ∀ᶠ n in atTop, ∀ θ, θ ≠ θ₀ → ratio (p θ₀) (p θ) X n ω < 1 :=
    eventually_all.mpr fun θ => by
      by_cases k : θ = θ₀
      · exact Eventually.of_forall fun _ l => (l k).elim
      · filter_upwards [(h θ k).eventually_lt_const one_pos] with n l _ using l
  obtain ⟨n₀, hn⟩ := eventually_atTop.mp ev
  refine ⟨n₀, fun n k θ l => ?_⟩
  have := hn n k θ l
  rwa [duel, div_lt_one (show 0 < lik p X n θ₀ ω from Finset.prod_pos fun i _ => pos i)] at this

omit [Fintype Θ] [LinearOrder Θ] [∀ θ, IsProbabilityMeasure (L θ)] in
/-- The last remark: under equal laws the observations have the same joint law. -/
lemma alike {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω' → S} {θ : Θ} (h : L θ = L θ₀) (hX : Sample P (L θ₀) X) (hY : Sample P' (L θ) Y)
    (n : ℕ) : P'.map (fun ω (i : Fin n) => Y i ω) = P.map (fun ω (i : Fin n) => X i ω) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hX.meas i).aemeasurable).mp
      (hX.indep.precomp Fin.val_injective),
    (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hY.meas i).aemeasurable).mp
      (hY.indep.precomp Fin.val_injective)]
  simp only [hX.law, hY.law, h]

/-- prob.statistics.maximum.proof. The chance of a wrong estimate, the final victory of the true
parameter, and the remark on parameters with equal laws. -/
theorem maximum [Nonempty Θ] (hp : ∀ θ, Density μ (L θ) (p θ)) (hX : Sample P (L θ₀) X) :
    (∀ n θ, MeasurableSet {ω | mle p X n ω = θ}) ∧
    ((∀ θ, θ ≠ θ₀ → L θ ≠ L θ₀) →
      (∀ θ, θ ≠ θ₀ → affinity μ (p θ₀) (p θ) < 1) ∧
      (∀ n, P.real {ω | mle p X n ω ≠ θ₀} ≤
        ∑ θ ∈ Finset.univ.erase θ₀, affinity μ (p θ₀) (p θ) ^ n) ∧
      ∀ᵐ ω ∂P, ∃ n₀, ∀ n, n₀ ≤ n →
        (∀ θ, θ ≠ θ₀ → lik p X n θ ω < lik p X n θ₀ ω) ∧ mle p X n ω = θ₀) ∧
    (∀ θ, L θ = L θ₀ → ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω')
      [IsProbabilityMeasure P'] (Y : ℕ → Ω' → S), Sample P' (L θ) Y → ∀ n : ℕ,
      P'.map (fun ω (i : Fin n) => Y i ω) = P.map (fun ω (i : Fin n) => X i ω)) := by
  refine ⟨mle_measurable hp hX, fun ne => ⟨fun θ h => ?_, error hp hX, ?_⟩,
    fun θ h _ _ _ _ _ hY n => alike h hX hY n⟩
  · obtain ⟨_, a, b⟩ := (Affinity.affinity_bounds (hp θ₀) (hp θ) hX).1
    exact lt_of_le_of_ne a (mt b.mp (ne θ h).symm)
  · filter_upwards [eventually_first hp ne hX] with ω ⟨n₀, h⟩
    refine ⟨n₀, fun n k => ⟨h n k, ?_⟩⟩
    by_contra c
    exact (h n k _ c).not_ge (mle_spec p X n ω θ₀)

end Arche.Lessons.Statistics.Maximum
