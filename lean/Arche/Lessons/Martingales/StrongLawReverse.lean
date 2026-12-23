import Arche.Lessons.Martingales.Reverse
import Arche.Lessons.LimitTheorems.ZeroOne

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Martingales.StrongLawReverse

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- The sum of the first `n` variables. -/
def S (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range n, X i ω

/-- The smallest σ-algebra for which `S n, S (n + 1), …` are measurable. -/
@[reducible] def late (X : ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ Set.Ici n, MeasurableSpace.comap (S X k) inferInstance

lemma S_meas (hm : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (S X n) :=
  Finset.measurable_sum _ fun i _ => hm i

lemma late_le (hm : ∀ i, Measurable (X i)) (n : ℕ) : late X n ≤ mΩ :=
  iSup₂_le fun k _ => (S_meas hm k).comap_le

lemma late_anti : Antitone (late X) := fun _ _ h =>
  iSup₂_le fun k hk => le_iSup₂ (f := fun k (_ : k ∈ Set.Ici _) =>
    MeasurableSpace.comap (S X k) inferInstance) k (le_trans h hk)

lemma S_late (n : ℕ) : Measurable[late X n] (S X n) :=
  (comap_measurable (S X n)).mono (le_iSup₂ (f := fun k (_ : k ∈ Set.Ici n) =>
    MeasurableSpace.comap (S X k) inferInstance) n (Set.mem_Ici.mpr le_rfl)) le_rfl

/-- The sum of the first `n` terms of a sequence, and the terms after them. -/
def known (n : ℕ) (x : ℕ → ℝ) : ℝ × (ℕ → ℝ) := (∑ i ∈ range n, x i, fun j => x (n + j))

lemma known_meas (n : ℕ) : Measurable (known n) := by unfold known; fun_prop

/-- The events of `late X n` are determined by `S n, X n, X (n + 1), …`. -/
lemma late_known {n : ℕ} {A : Set Ω} (hA : MeasurableSet[late X n] A) :
    ∃ B, MeasurableSet B ∧ A = (fun ω => known n fun i => X i ω) ⁻¹' B := by
  have le : late X n ≤ MeasurableSpace.comap (fun ω => known n fun i => X i ω) inferInstance := by
    refine iSup₂_le fun k hk => ?_
    rintro _ ⟨B, hB, rfl⟩
    let g (z : ℝ × (ℕ → ℝ)) : ℝ := z.1 + ∑ j ∈ range (k - n), z.2 j
    have hg : Measurable g := by unfold g; fun_prop
    refine ⟨g ⁻¹' B, hg hB, ?_⟩
    ext ω
    have : g (known n fun i => X i ω) = S X k ω := by
      simp only [g, known, S]
      rw [← sum_range_add (fun i => X i ω) n (k - n), Nat.add_sub_cancel' hk]
    simp only [Set.mem_preimage, this]
  obtain ⟨B, hB, e⟩ := le A hA
  exact ⟨B, hB, e.symm⟩

/-- The variables can be exchanged: the joint law does not change. -/
lemma joint (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (s : Equiv.Perm ℕ) :
    μ.map (fun ω j => X (s j) ω) = μ.map (fun ω j => X j ω) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hi,
    (iIndepFun_iff_map_fun_eq_infinitePi_map fun j => hm (s j)).mp (hi.precomp s.injective)]
  congr 1
  funext j
  rw [(hd (s j)).map_eq, (hd j).map_eq]

lemma exchange (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n i : ℕ} (h : i < n) {A : Set Ω}
    (hA : MeasurableSet[late X n] A) : ∫ ω in A, X i ω ∂μ = ∫ ω in A, X 0 ω ∂μ := by
  have mA := late_le hm n A hA
  obtain ⟨B, hB, rfl⟩ := late_known hA
  let G (x : ℕ → ℝ) : ℝ := (known n ⁻¹' B).indicator (fun x => x i) x
  have hG : Measurable G := (measurable_pi_apply i).indicator (known_meas n hB)
  let s : Equiv.Perm ℕ := Equiv.swap i 0
  have path : Measurable fun ω j => X j ω := measurable_pi_iff.mpr hm
  have path' : Measurable fun ω j => X (s j) ω := measurable_pi_iff.mpr fun j => hm (s j)
  have same (ω : Ω) : known n (fun j => X (s j) ω) = known n fun j => X j ω := by
    refine Prod.ext ?_ ?_
    · change ∑ j ∈ range n, X (s j) ω = ∑ j ∈ range n, X j ω
      refine Finset.sum_equiv s (fun j => ?_) fun j _ => rfl
      simp only [mem_range, s]
      rcases eq_or_ne j i with rfl | h1
      · rw [Equiv.swap_apply_left]; omega
      · rcases eq_or_ne j 0 with rfl | h2
        · rw [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · funext j
      simp only [known, s]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  calc _ = ∫ ω, G (fun j => X j ω) ∂μ := by rw [← integral_indicator mA]; rfl
    _ = ∫ x, G x ∂(μ.map fun ω j => X j ω) :=
        (integral_map path.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ x, G x ∂(μ.map fun ω j => X (s j) ω) := by rw [joint hm hi hd s]
    _ = ∫ ω, G (fun j => X (s j) ω) ∂μ := integral_map path'.aemeasurable hG.aestronglyMeasurable
    _ = _ := by
        rw [← integral_indicator mA]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        have iff : (fun j => X (s j) ω) ∈ known n ⁻¹' B ↔
            ω ∈ (fun ω => known n fun i => X i ω) ⁻¹' B := by
          rw [Set.mem_preimage, same ω, Set.mem_preimage]
        by_cases c : ω ∈ (fun ω => known n fun i => X i ω) ⁻¹' B
        · simp only [G]
          rw [Set.indicator_of_mem c, Set.indicator_of_mem (iff.mpr c)]
          simp only [s, Equiv.swap_apply_left]
        · simp only [G]
          rw [Set.indicator_of_notMem c, Set.indicator_of_notMem fun d => c (iff.mp d)]

/-- Step 1. The estimate of the first variable from the sums is the mean of the first `n`. -/
lemma stepOne (hm : ∀ i, Measurable (X i)) (hint : Integrable (X 0) μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ} (hn : 0 < n) :
    μ[X 0 | late X n] =ᵐ[μ] fun ω => S X n ω / n := by
  have int (i : ℕ) : Integrable (X i) μ := (hd i).integrable_iff.mpr hint
  have le := late_le hm n
  have each : ∀ i ∈ range n, μ[X i | late X n] =ᵐ[μ] μ[X 0 | late X n] := fun i h =>
    (ae_eq_condExp_of_forall_setIntegral_eq le (int i) (fun _ _ _ => integrable_condExp.integrableOn)
      (fun A hA _ => by
        rw [setIntegral_condExp le (int 0) hA, exchange hm hi hd (mem_range.mp h) hA])
      stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have e : S X n = ∑ i ∈ range n, X i := by funext ω; simp [S]
  have own : μ[S X n | late X n] = S X n :=
    condExp_of_stronglyMeasurable le (S_late n).stronglyMeasurable
      (e ▸ integrable_finsetSum' _ fun i _ => int i)
  have sum : μ[S X n | late X n] =ᵐ[μ] ∑ i ∈ range n, μ[X i | late X n] := by
    rw [e]
    exact condExp_finsetSum (fun i _ => int i) _
  rw [own] at sum
  filter_upwards [sum, eventuallyEq_sum each] with ω h1 h2
  rw [h1, h2]
  have : (n : ℝ) ≠ 0 := by positivity
  simp [this]

/-! ### Step 2 -/

/-- The event that no limit point of `S n / n` lies above `y`. -/
def low (X : ℕ → Ω → ℝ) (y : ℝ) : Set Ω :=
  {ω | ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, S X n ω / n < y + 1 / ((j : ℝ) + 1)}

/-- The first `m` variables do not matter for this event. -/
lemma low_tail (y : ℝ) (m : ℕ) : low X y =
    {ω | ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, (∑ i ∈ Ico m n, X i ω) / n < y + 1 / ((j : ℝ) + 1)} := by
  have gap (ω : Ω) : Tendsto (fun n : ℕ => S X m ω / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have split (ω : Ω) : ∀ n ≥ m, S X n ω / n = S X m ω / n + (∑ i ∈ Ico m n, X i ω) / n := by
    intro n hn
    rw [← add_div, S, S, sum_range_add_sum_Ico _ hn]
  have move {u v : ℕ → ℝ} (h : Tendsto (fun n => u n - v n) atTop (𝓝 0))
      (hv : ∀ j : ℕ, ∀ᶠ n in atTop, v n < y + 1 / ((j : ℝ) + 1)) (j : ℕ) :
      ∀ᶠ n in atTop, u n < y + 1 / ((j : ℝ) + 1) := by
    have p : 0 < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos p)
    filter_upwards [hv i, h.eventually (gt_mem_nhds (half_pos p))] with n a b
    linarith
  ext ω
  constructor
  · refine fun h => move ?_ h
    have := (gap ω).neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [split ω n hn]; ring
  · refine fun h => move ?_ h
    refine (gap ω).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [split ω n hn]; ring

lemma low_measurable (y : ℝ) (m : ℕ) :
    MeasurableSet[⨆ i ∈ Set.Ici m, MeasurableSpace.comap (X i) inferInstance] (low X y) := by
  rw [low_tail y m]
  let T : MeasurableSpace Ω := ⨆ i ∈ Set.Ici m, MeasurableSpace.comap (X i) inferInstance
  have hX (i : ℕ) (h : m ≤ i) : Measurable[T] (X i) :=
    (comap_measurable (X i)).mono (le_iSup₂ (f := fun i (_ : i ∈ Set.Ici m) =>
      MeasurableSpace.comap (X i) inferInstance) i h) le_rfl
  have hs (n : ℕ) : Measurable[T] fun ω => (∑ i ∈ Ico m n, X i ω) / n :=
    Measurable.div_const (Finset.measurable_sum _ fun i hi => hX i (mem_Ico.mp hi).1) _
  have e : {ω | ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, (∑ i ∈ Ico m n, X i ω) / n < y + 1 / ((j : ℝ) + 1)} =
      ⋂ j : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n,
        (fun ω => (∑ i ∈ Ico m n, X i ω) / n) ⁻¹' Set.Iio (y + 1 / ((j : ℝ) + 1)) := by
    ext ω
    simp [eventually_atTop]
  rw [e]
  exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => hs n measurableSet_Iio

lemma measurableLaw (hm : ∀ i, Measurable (X i)) (hint : Integrable (X 0) μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  obtain ⟨as, mean⟩ := Reverse.reverse (X := X 0) (late_le hm) late_anti hint
  set Y : Ω → ℝ := μ[X 0 | ⨅ n, late X n] with hY
  have iY : Integrable Y μ := integrable_condExp
  have ones : ∀ᵐ ω ∂μ, ∀ n : ℕ, (μ[X 0 | late X (n + 1)]) ω = S X (n + 1) ω / (n + 1 : ℕ) :=
    ae_all_iff.mpr fun n => stepOne hm hint hi hd n.succ_pos
  have conv : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 (Y ω)) := by
    filter_upwards [as, ones] with ω a b
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    exact ((tendsto_add_atTop_iff_nat 1).mpr a).congr b
  -- the events `Y ≤ y` are tail events, up to events of probability `0`
  have tail (y : ℝ) : (∀ᵐ ω ∂μ, y < Y ω) ∨ ∀ᵐ ω ∂μ, Y ω ≤ y := by
    have same : ∀ᵐ ω ∂μ, ω ∈ low X y ↔ Y ω ≤ y := by
      filter_upwards [conv] with ω h
      constructor
      · intro l
        have lim : Tendsto (fun j : ℕ => y + 1 / ((j : ℝ) + 1)) atTop (𝓝 y) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add y
        exact ge_of_tendsto' lim fun j => le_of_tendsto h ((l j).mono fun _ => le_of_lt)
      · intro l j
        have : 0 < 1 / ((j : ℝ) + 1) := by positivity
        exact h.eventually (gt_mem_nhds (by linarith))
    rcases LimitTheorems.ZeroOne.tailEvent (fun i => (hm i).comap_le) hi
      (low_measurable (X := X) y) with h | h
    · left
      filter_upwards [same, measure_eq_zero_iff_ae_notMem.mp h] with ω a b
      exact not_le.mp fun c => b (a.mpr c)
    · right
      have ms := (iSup₂_le fun i _ => (hm i).comap_le :
        (⨆ i ∈ Set.Ici 0, MeasurableSpace.comap (X i) inferInstance) ≤ mΩ) _ (low_measurable y 0)
      filter_upwards [same, (prob_compl_eq_zero_iff ms).mpr h |> measure_eq_zero_iff_ae_notMem.mp]
        with ω a b
      exact a.mp (not_not.mp b)
  -- so `Y` is almost surely a constant
  obtain ⟨c, hc⟩ : ∃ c, ∀ᵐ ω ∂μ, Y ω = c := by
    let L : Set ℝ := {y | ∀ᵐ ω ∂μ, y < Y ω}
    have ne : L.Nonempty := by
      by_contra no
      have all : ∀ᵐ ω ∂μ, ∀ n : ℕ, Y ω ≤ -n := ae_all_iff.mpr fun n =>
        (tail (-n)).resolve_left fun h => no ⟨_, h⟩
      obtain ⟨ω, h⟩ := all.exists
      obtain ⟨n, hn⟩ := exists_nat_gt (-Y ω)
      linarith [h n]
    have bdd : BddAbove L := by
      by_contra no
      have all : ∀ᵐ ω ∂μ, ∀ n : ℕ, (n : ℝ) < Y ω := ae_all_iff.mpr fun n => by
        obtain ⟨y, hy, l⟩ := not_bddAbove_iff.mp no n
        exact hy.mono fun ω h => l.trans h
      obtain ⟨ω, h⟩ := all.exists
      obtain ⟨n, hn⟩ := exists_nat_gt (Y ω)
      linarith [h n]
    refine ⟨sSup L, ?_⟩
    have up : ∀ᵐ ω ∂μ, ∀ j : ℕ, Y ω ≤ sSup L + 1 / ((j : ℝ) + 1) := ae_all_iff.mpr fun j =>
      (tail _).resolve_left fun h => by
        have := le_csSup bdd h
        have : 0 < 1 / ((j : ℝ) + 1) := by positivity
        linarith
    have down : ∀ᵐ ω ∂μ, ∀ j : ℕ, sSup L - 1 / ((j : ℝ) + 1) < Y ω := ae_all_iff.mpr fun j => by
      have : 0 < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨y, hy, l⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup L) this)
      exact hy.mono fun ω h => l.trans h
    filter_upwards [up, down] with ω a b
    have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine le_antisymm (ge_of_tendsto' (by simpa using z.const_add (sSup L)) a)
      (le_of_tendsto' (by simpa using z.const_sub (sSup L)) fun j => (b j).le)
  -- the constant is the limit of the means of `S n / n`
  have value : ∫ ω, Y ω ∂μ = ∫ ω, X 0 ω ∂μ := by
    have lim : Tendsto (fun n => ∫ ω, (μ[X 0 | late X n]) ω ∂μ) atTop (𝓝 (∫ ω, Y ω ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) mean
      rw [← integral_sub integrable_condExp iY]
      exact norm_integral_le_integral_norm _
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => ?_)
    exact (integral_condExp (late_le hm n)).symm
  have : c = ∫ ω, X 0 ω ∂μ := by
    rw [← value, integral_congr_ae hc]
    simp
  filter_upwards [conv, hc] with ω a b
  rwa [b, this] at a

/-- prob.martingales.strong-law.proof-by-losing-information. Kolmogorov's strong law, by the
estimates of the first variable from the sums `S n, S (n + 1), …`. -/
theorem strongLaw (hint : Integrable (X 0) μ) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) := by
  -- measurable versions of the variables
  let X' (i : ℕ) : Ω → ℝ := (hd i).aemeasurable_fst.mk (X i)
  have e (i : ℕ) : X i =ᵐ[μ] X' i := (hd i).aemeasurable_fst.ae_eq_mk
  have m (i : ℕ) : Measurable (X' i) := (hd i).aemeasurable_fst.measurable_mk
  have d (i : ℕ) : IdentDistrib (X' i) (X' 0) μ μ :=
    ((IdentDistrib.of_ae_eq (hd i).aemeasurable_fst (e i)).symm.trans (hd i)).trans
      (IdentDistrib.of_ae_eq (hd 0).aemeasurable_fst (e 0))
  have main := measurableLaw m (hint.congr (e 0)) (hi.congr e) d
  rw [← integral_congr_ae (e 0)] at main
  filter_upwards [main, ae_all_iff.mpr e] with ω a b
  simpa only [S, b] using a

end Arche.Lessons.Martingales.StrongLawReverse
