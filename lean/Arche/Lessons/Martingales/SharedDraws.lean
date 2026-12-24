import Mathlib
import Arche.Lessons.Martingales.Stopping

/-! Auxiliary lemmas on independent draws `ξ 0, ξ 1, …`: what is known after `n` draws, the first
time at which something happens, and the block argument for the mean of a waiting time. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Martingales.SharedDraws

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E] {μ : Measure Ω}
  {ξ : ℕ → Ω → E}

section index
variable {ι : Type*} {ξ : ι → Ω → E}

/-- The σ-algebra of the draws with an index in `S`. -/
@[reducible] def draws (ξ : ι → Ω → E) (S : Set ι) : MeasurableSpace Ω := ⨆ i ∈ S, mE.comap (ξ i)

lemma draws_le (hm : ∀ i, Measurable (ξ i)) (S : Set ι) : draws ξ S ≤ mΩ :=
  iSup₂_le fun i _ => (hm i).comap_le

omit mΩ in
lemma draws_mono {S T : Set ι} (h : S ⊆ T) : draws ξ S ≤ draws ξ T :=
  iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ∈ T) => mE.comap (ξ i)) i (h hi)

omit mΩ in
lemma draw_measurable {S : Set ι} {i : ι} (h : i ∈ S) : Measurable[draws ξ S] (ξ i) :=
  (comap_measurable (ξ i)).mono (le_iSup₂ (f := fun i (_ : i ∈ S) => mE.comap (ξ i)) i h) le_rfl

lemma indep_draws (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ) {S T : Set ι}
    (h : Disjoint S T) : Indep (draws ξ S) (draws ξ T) μ :=
  indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi h

/-- The draws of a finite set of indices are independent. -/
lemma all_draws (hi : iIndepFun ξ μ) (s : Finset ι) {C : ι → Set E}
    (hC : ∀ i, MeasurableSet (C i)) :
    μ.real {ω | ∀ i ∈ s, ξ i ω ∈ C i} = ∏ i ∈ s, μ.real {ω | ξ i ω ∈ C i} := by
  have h := hi.measure_inter_preimage_eq_mul s (fun i _ => hC i)
  have e : {ω | ∀ i ∈ s, ξ i ω ∈ C i} = ⋂ i ∈ s, ξ i ⁻¹' C i := by ext; simp
  rw [measureReal_def, e, h, ENNReal.toReal_prod]
  rfl

end index

/-- What is known after `n` draws: the σ-algebra of `ξ 0, …, ξ (n - 1)`. -/
def past (hm : ∀ i, Measurable (ξ i)) : Filtration ℕ mΩ where
  seq n := draws ξ (Set.Iio n)
  mono' _ _ h := draws_mono (Set.Iio_subset_Iio h)
  le' _ := draws_le hm _

lemma past_measurable (hm : ∀ i, Measurable (ξ i)) {i n : ℕ} (h : i < n) :
    Measurable[past hm n] (ξ i) := draw_measurable (S := Set.Iio n) h

/-- A draw is independent of the draws before it. -/
lemma next_mean [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (n : ℕ) {g : E → ℝ} (hg : Measurable g) :
    μ[fun ω => g (ξ n ω) | past hm n] =ᵐ[μ] fun _ => ∫ ω, g (ξ n ω) ∂μ := by
  refine condExp_indep_eq (draws_le hm {n}) ((past hm).le n)
    (hg.comp (draw_measurable (Set.mem_singleton n))).stronglyMeasurable (indep_draws hm hi ?_)
  simp

/-! ### The first time -/

/-- The first `n` with `ω ∈ A n`, and `⊤` if there is none. -/
def first (A : ℕ → Set Ω) (ω : Ω) : WithTop ℕ := by
  classical
  exact if h : ∃ n, ω ∈ A n then WithTop.some (Nat.find h) else ⊤

omit mΩ in
lemma first_le {A : ℕ → Set Ω} {ω : Ω} {n : ℕ} : first A ω ≤ WithTop.some n ↔ ∃ m ≤ n, ω ∈ A m := by
  classical
  unfold first
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    simp only [Nat.find_le_iff]
  · exact ⟨fun e => absurd (top_le_iff.mp e) WithTop.coe_ne_top, fun ⟨m, _, hm⟩ => absurd ⟨m, hm⟩ h⟩

omit mΩ in
lemma lt_first {A : ℕ → Set Ω} {ω : Ω} {n : ℕ} : WithTop.some n < first A ω ↔ ∀ m ≤ n, ω ∉ A m := by
  rw [← not_le, first_le]
  push Not
  rfl

omit mΩ in
lemma first_mem {A : ℕ → Set Ω} {ω : Ω} {n : ℕ} (h : first A ω = WithTop.some n) :
    ω ∈ A n ∧ ∀ m < n, ω ∉ A m := by
  obtain ⟨m, hm, ha⟩ := first_le.mp h.le
  have least (j : ℕ) (hj : j < n) : ω ∉ A j :=
    lt_first.mp (by rw [h]; exact WithTop.coe_lt_coe.mpr hj) j le_rfl
  rcases hm.lt_or_eq with e | e
  · exact absurd ha (least m e)
  · exact ⟨e ▸ ha, least⟩

lemma first_stopping {F : Filtration ℕ mΩ} {A : ℕ → Set Ω} (h : ∀ n, MeasurableSet[F n] (A n)) :
    IsStoppingTime F (first A) := by
  intro n
  have : {ω | first A ω ≤ WithTop.some n} = ⋃ m ∈ Set.Iic n, A m := by
    ext ω
    simpa using first_le (A := A) (ω := ω) (n := n)
  change MeasurableSet[F n] {ω | first A ω ≤ WithTop.some n}
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun m hm => F.mono hm _ (h m)

/-! ### The block argument -/

/-- The mean of a time is the sum of the probabilities that it is later than `n`. -/
lemma mean_eq_tsum {τ : Ω → WithTop ℕ} (h : ∀ n : ℕ, MeasurableSet {ω | WithTop.some n < τ ω}) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∑' n : ℕ, μ {ω | WithTop.some n < τ ω} := by
  have e (t : WithTop ℕ) : ENat.toENNReal t = ∑' n : ℕ, if WithTop.some n < t then (1 : ℝ≥0∞) else 0 := by
    induction t using WithTop.recTopCoe with
    | top => simp; rfl
    | coe k =>
      rw [tsum_eq_sum (s := range k)]
      · rw [sum_congr rfl fun n hn => ite_eq_left (WithTop.coe_lt_coe.mpr (mem_range.mp hn))]
        rw [sum_const, card_range, nsmul_eq_mul, mul_one]
        rfl
      · intro n hn
        exact ite_eq_right fun e => hn (mem_range.mpr (WithTop.coe_lt_coe.mp e))
  simp_rw [e]
  rw [lintegral_tsum fun n => (Measurable.ite (h n) measurable_const measurable_const).aemeasurable]
  refine tsum_congr fun n => ?_
  refine (lintegral_congr fun ω => ?_).trans (lintegral_indicator_one (h n))
  simp [Set.indicator]

/-- If in each block of `L` draws the waiting ends with a probability of at least `ρ`, whatever
happened before, then the probability to wait longer than `j` blocks is at most `(1 - ρ)^j`. -/
lemma block_decay [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    {τ : Ω → WithTop ℕ} (hs : IsStoppingTime (past hm) τ) (L : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1)
    (B : ℕ → Set Ω) (hB : ∀ j, MeasurableSet[draws ξ (Set.Ico (j * L) ((j + 1) * L))] (B j))
    (hp : ∀ j, ρ ≤ μ.real (B j))
    (stop : ∀ j, ∀ ω ∈ B j, WithTop.some (j * L) < τ ω → τ ω ≤ WithTop.some ((j + 1) * L)) (j : ℕ) :
    μ.real {ω | WithTop.some (j * L) < τ ω} ≤ (1 - ρ) ^ j := by
  have late (n : ℕ) : MeasurableSet[past hm n] {ω | WithTop.some n < τ ω} := by
    convert (hs n).compl using 1
    ext ω
    simp
  induction j with
  | zero => simp
  | succ j ih =>
    have sub : {ω | WithTop.some ((j + 1) * L) < τ ω} ⊆
        {ω | WithTop.some (j * L) < τ ω} ∩ (B j)ᶜ := by
      intro ω h
      have a : WithTop.some (j * L) < τ ω :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.mul_le_mul_right L j.le_succ)) h
      exact ⟨a, fun b => absurd (stop j ω b a) (not_le.mpr h)⟩
    have ind : Indep (past hm (j * L)) (draws ξ (Set.Ico (j * L) ((j + 1) * L))) μ :=
      indep_draws hm hi (Set.disjoint_left.mpr fun x a b => absurd b.1 (not_le.mpr a))
    have mul := (Indep_iff _ _ _).mp ind _ _ (late (j * L)) (hB j).compl
    refine (measureReal_mono sub).trans ?_
    rw [measureReal_def, mul, ENNReal.toReal_mul, pow_succ]
    refine mul_le_mul ih ?_ ENNReal.toReal_nonneg (pow_nonneg (by linarith) _)
    have := probReal_compl_eq_one_sub (μ := μ) (draws_le hm _ _ (hB j))
    rw [measureReal_def] at this
    rw [this]
    linarith [hp j]

/-- So the waiting time has a finite mean. -/
lemma block_mean [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    {τ : Ω → WithTop ℕ} (hs : IsStoppingTime (past hm) τ) {L : ℕ} (hL : 0 < L) {ρ : ℝ}
    (h0 : 0 < ρ) (hρ : ρ ≤ 1)
    (B : ℕ → Set Ω) (hB : ∀ j, MeasurableSet[draws ξ (Set.Ico (j * L) ((j + 1) * L))] (B j))
    (hp : ∀ j, ρ ≤ μ.real (B j))
    (stop : ∀ j, ∀ ω ∈ B j, WithTop.some (j * L) < τ ω → τ ω ≤ WithTop.some ((j + 1) * L)) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ < ∞ := by
  have late (n : ℕ) : MeasurableSet {ω | WithTop.some n < τ ω} := by
    convert ((past hm).le n _ (hs n)).compl using 1
    ext ω
    simp
  rw [mean_eq_tsum late]
  have : NeZero L := ⟨hL.ne'⟩
  rw [← (Nat.divModEquiv L).symm.tsum_eq,
    tsum_prod (f := fun j r => μ {ω | WithTop.some ((Nat.divModEquiv L).symm (j, r)) < τ ω})]
  have bound (j : ℕ) : ∑' r : Fin L, μ {ω | WithTop.some ((Nat.divModEquiv L).symm (j, r)) < τ ω} ≤
      L * ENNReal.ofReal ((1 - ρ) ^ j) := by
    rw [tsum_fintype]
    refine (sum_le_card_nsmul _ _ (ENNReal.ofReal ((1 - ρ) ^ j)) fun r _ => ?_).trans (by simp)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal
      (le_trans (measureReal_mono fun ω h => ?_) (block_decay hm hi hs L hρ B hB hp stop j))
    have h' : WithTop.some ((Nat.divModEquiv L).symm (j, r)) < τ ω := h
    refine lt_of_le_of_lt (WithTop.coe_le_coe.mpr ?_) h'
    simp [Nat.divModEquiv]
  refine (tsum_le_tsum bound).trans_lt ?_
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => pow_nonneg (by linarith) j)
    (summable_geometric_of_lt_one (by linarith) (by linarith))]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top L) ENNReal.ofReal_lt_top

/-- A time with a finite mean is almost surely finite. -/
lemma finite_ae {τ : Ω → WithTop ℕ} (h : ∀ n : ℕ, MeasurableSet {ω | WithTop.some n < τ ω})
    (hf : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ < ∞) : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := by
  rw [ae_iff]
  rw [mean_eq_tsum h] at hf
  have lim := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hf.ne
  refine le_antisymm (ge_of_tendsto' lim fun n => measure_mono fun ω hw => ?_) bot_le
  have : τ ω = ⊤ := not_not.mp hw
  simp only [Set.mem_ofPred, this]
  exact WithTop.coe_lt_top n

/-! ### Fair bets on the next draw -/

/-- If the change at each draw is a sum of stakes, fixed before the draw, times gains with the mean
`0`, then the process is a martingale. -/
lemma fair_bets [IsProbabilityMeasure μ] (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    {κ : Type*} (s : Finset κ) {Y : κ → ℕ → Ω → ℝ} {g : κ → E → ℝ} {M : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hY : ∀ k n, Measurable[past hm n] (Y k n)) (hb : ∀ k n ω, |Y k n ω| ≤ c n)
    (hg : ∀ k, Measurable (g k)) (hgi : ∀ k n, Integrable (fun ω => g k (ξ n ω)) μ)
    (h0 : ∀ k n, ∫ ω, g k (ξ n ω) ∂μ = 0) {x : ℝ} (start : ∀ ω, M 0 ω = x)
    (step : ∀ n ω, M (n + 1) ω = M n ω + ∑ k ∈ s, Y k n ω * g k (ξ n ω)) :
    Martingale M (past hm) μ := by
  have mul (k n) : Integrable (fun ω => Y k n ω * g k (ξ n ω)) μ :=
    (hgi k n).bdd_mul (c := c n) ((hY k n).mono ((past hm).le n) le_rfl).aestronglyMeasurable
      (ae_of_all _ (hb k n))
  have all (n) : Measurable[past hm n] (M n) ∧ Integrable (M n) μ := by
    induction n with
    | zero =>
      rw [show M 0 = fun _ => x from funext start]
      exact ⟨measurable_const, integrable_const x⟩
    | succ n ih =>
      rw [show M (n + 1) = fun ω => M n ω + ∑ k ∈ s, Y k n ω * g k (ξ n ω) from funext (step n)]
      refine ⟨(ih.1.mono ((past hm).mono n.le_succ) le_rfl).add
        (Finset.measurable_sum _ fun k _ => ?_), ih.2.add (integrable_finsetSum _ fun k _ => mul k n)⟩
      exact ((hY k n).mono ((past hm).mono n.le_succ) le_rfl).mul
        ((hg k).comp (past_measurable hm n.lt_succ_self))
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => (all n).1.stronglyMeasurable)
    (fun n => (all n).2) fun n => ?_
  have e : M (n + 1) - M n = ∑ k ∈ s, (Y k n * fun ω => g k (ξ n ω)) := by
    funext ω
    simp [step n ω]
  rw [e]
  refine (condExp_finsetSum (fun k _ => mul k n) _).trans ?_
  have each : ∀ k ∈ s, μ[Y k n * fun ω => g k (ξ n ω) | past hm n] =ᵐ[μ] 0 := by
    intro k _
    refine (condExp_mul_of_stronglyMeasurable_left (hY k n).stronglyMeasurable (mul k n)
      (hgi k n)).trans ?_
    filter_upwards [next_mean hm hi n (hg k)] with ω h
    simp [h, h0 k n]
  refine (eventuallyEq_sum each).trans ?_
  simp

/-! ### Times cut off at `n` -/

/-- The bounded time `min(n, τ)`, as a natural number. -/
def cap (n : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℕ := (min (WithTop.some n) (τ ω)).untopD 0

omit mΩ in
lemma cap_coe (n : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    WithTop.some (cap n τ ω) = min (WithTop.some n) (τ ω) := by
  unfold cap
  cases τ ω with
  | top => rw [min_top_right]; rfl
  | coe k => rw [← WithTop.coe_min]; rfl

omit mΩ in
lemma cap_le (n : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : cap n τ ω ≤ n :=
  WithTop.coe_le_coe.mp ((cap_coe n τ ω).trans_le (min_le_left _ _))

omit mΩ in
lemma cap_le_time (n : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) : WithTop.some (cap n τ ω) ≤ τ ω :=
  (cap_coe n τ ω).trans_le (min_le_right _ _)

omit mΩ in
lemma cap_eq {n k : ℕ} {τ : Ω → WithTop ℕ} {ω : Ω} (h : τ ω = WithTop.some k) :
    cap n τ ω = min n k := by
  unfold cap
  rw [h, ← WithTop.coe_min]; rfl

lemma cap_stopping {F : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (h : IsStoppingTime F τ) (n : ℕ) :
    IsStoppingTime F fun ω => WithTop.some (cap n τ ω) := by
  have := (isStoppingTime_const F n).min h
  exact (funext (cap_coe n τ) : (fun ω => WithTop.some (cap n τ ω)) = _) ▸ this

lemma cap_measurable {F : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (h : IsStoppingTime F τ) (n : ℕ) :
    Measurable (cap n τ) := by
  refine measurable_of_Iic fun k => ?_
  convert F.le k _ (cap_stopping h n k) using 1
  ext ω
  simp

lemma cap_integrable [IsFiniteMeasure μ] {F : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}
    (h : IsStoppingTime F τ) (n : ℕ) : Integrable (fun ω => (cap n τ ω : ℝ)) μ :=
  Integrable.of_bound (measurable_from_top.comp (cap_measurable h n)).aestronglyMeasurable n
    (ae_of_all _ fun ω => by
      rw [Real.norm_natCast]; exact_mod_cast cap_le n τ ω)

/-- A stopping time with a finite mean is almost surely finite. -/
lemma time_finite {F : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (h : IsStoppingTime F τ)
    (hf : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ < ∞) : ∀ᵐ ω ∂μ, τ ω < ⊤ := by
  refine (finite_ae (fun n => ?_) hf).mono fun _ e => lt_top_iff_ne_top.mpr e
  convert (F.le n _ (h n)).compl using 1
  ext ω
  simp

/-- The mean of a time as a real number. -/
lemma mean_toReal {F : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (h : IsStoppingTime F τ)
    (hf : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ < ∞) :
    Integrable (fun ω => (((τ ω).untopD 0 : ℕ) : ℝ)) μ ∧
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ENNReal.ofReal (∫ ω, (((τ ω).untopD 0 : ℕ) : ℝ) ∂μ) := by
  have fin := time_finite h hf
  have i := (Stopping.time h fin hf.ne).2
  have eq : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (((τ ω).untopD 0 : ℕ) : ℝ) ∂μ := by
    refine lintegral_congr_ae (fin.mono fun ω hw => ?_)
    cases e : τ ω with
    | top => exact absurd e hw.ne
    | coe k =>
      simp only [e]
      rw [WithTop.untopD_coe, ENNReal.ofReal_natCast]
      rfl
  exact ⟨i, by rw [eq, ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => by positivity)]⟩

/-- Monotone convergence: a bound for the means of `min(n, τ)` bounds the mean of `τ`. -/
lemma mean_le {F : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (h : IsStoppingTime F τ) {c : ℝ≥0∞}
    (hc : ∀ n, ∫⁻ ω, (cap n τ ω : ℝ≥0∞) ∂μ ≤ c) : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≤ c := by
  have lim (ω : Ω) : Tendsto (fun n => (cap n τ ω : ℝ≥0∞)) atTop (𝓝 (ENat.toENNReal (τ ω))) := by
    cases e : τ ω with
    | top =>
      have : (fun n => (cap n τ ω : ℝ≥0∞)) = fun n : ℕ => (n : ℝ≥0∞) := by
        funext n
        have := cap_coe n τ ω
        rw [e, min_top_right] at this
        rw [WithTop.coe_injective this]
      rw [this]
      exact ENNReal.tendsto_nat_nhds_top
    | coe k =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [cap_eq e, min_eq_right hn]
      rfl
  calc _ = ∫⁻ ω, liminf (fun n => (cap n τ ω : ℝ≥0∞)) atTop ∂μ :=
        lintegral_congr fun ω => (lim ω).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, (cap n τ ω : ℝ≥0∞) ∂μ) atTop :=
        lintegral_liminf_le fun n => measurable_from_top.comp (cap_measurable h n)
    _ ≤ c := liminf_le_of_frequently_le' (Frequently.of_forall hc)

end Arche.Lessons.Martingales.SharedDraws
