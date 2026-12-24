import Arche.Lessons.EntropyPrinciple.UpperBound
import Arche.Lessons.EntropyPrinciple.LimitMeasure

/-! The variational principle for the entropy, top.dynamics.variational-principle.proof:
steps 5 and 6 and the theorem. Steps 1 to 3 are in `UpperBound.lean`, step 4 is in `LimitMeasure.lean`. -/

open Filter Topology MeasureTheory Finset Real Function
open scoped Classical ENNReal
noncomputable section
namespace Arche.Lessons.EntropyPrinciple.VariationalPrinciple
open Arche.Lessons.Ergodic.Entropy (Obs block p total)
open Arche.Lessons.EntropyPrinciple.Entropy
open Arche.Lessons.EntropyPrinciple.UpperBound
open Arche.Lessons.EntropyPrinciple.LimitMeasure
open Arche.Lessons.Dynamics.Entropy (sep counts growth bound one)

variable {X S : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype S] {T : X → X} {μ : Measure X}

/-! ### Step 5 -/

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- Cutting the times `0,…,n-1` into blocks of length `m` that begin at `r, r+m, …`. The times left
over are among the first `m` and the last `m`. -/
lemma cut (hT : Measurable T) (ν : Measure X) [IsProbabilityMeasure ν] {f : X → S} (hf : Obs f)
    {m n r : ℕ} (hr : r < m) :
    h ν (block T f n) ≤ ∑ i ∈ range n with i % m = r ∧ i+m ≤ n, h ν (block T f m ∘ T^[i]) +
      2*m*log (Fintype.card S) := by
  have c := h_cover (μ := ν) (obs_block hT hf n) ({i ∈ range n | i % m = r ∧ i+m ≤ n})
    (range m ∪ Ico (n-m) n) (fun i => obs_comp (obs_block hT hf m) (hT.iterate i))
    (fun i => obs_comp hf (hT.iterate i)) (fun x y a b => funext fun t => by
      by_cases ht : t.val < m
      · exact b t (mem_union_left _ (mem_range.mpr ht))
      by_cases hs : n-m ≤ t.val
      · exact b t (mem_union_right _ (mem_Ico.mpr ⟨hs,t.isLt⟩))
      have m0 : 0 < m := by omega
      let j := (t.val-r)/m
      have d := Nat.mod_add_div (t.val-r) m
      have l := Nat.mod_lt (t.val-r) m0
      have e : (t.val-r) % m + (r+m*j) = t.val := by simp only [j]; omega
      have := congrFun (a (r+m*j) (mem_filter.mpr ⟨mem_range.mpr (by omega),
        by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr], by omega⟩)) ⟨_,l⟩
      simpa only [block, comp_apply, ← iterate_add_apply, e] using this)
  refine c.trans (add_le_add_right ?_ _)
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  have k0 : (0:ℝ) ≤ log (Fintype.card S) := log_natCast_nonneg _
  have le : ∀ i ∈ range m ∪ Ico (n-m) n, h ν (f ∘ T^[i]) ≤ log (Fintype.card S) := fun i _ =>
    h_card (obs_comp hf (hT.iterate i)) univ fun _ => mem_univ _
  refine (sum_le_card_nsmul _ _ _ le).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ k0
  have : #(range m ∪ Ico (n-m) n) ≤ 2*m := by
    refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]; omega
  exact_mod_cast this

omit [CompactSpace X] in
/-- Step 5 for any `ν`: add the cuts for `r = 0,…,m-1`, and use Jensen's inequality. -/
lemma cuts (hT : Continuous T) (ν : Measure X) [IsProbabilityMeasure ν] {f : X → S} (hf : Obs f)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    h ν (block T f n) / n ≤ h (orb T ν n) (block T f m) / m +
      2*m*log (Fintype.card S) / n := by
  have (i : Fin n) : IsProbabilityMeasure (ν.map T^[i.val]) :=
    (Measure.isProbabilityMeasure_map_iff (hT.iterate _).measurable.aemeasurable).mpr ‹_›
  have hb := obs_block hT.measurable hf m
  let F (i : ℕ) := h ν (block T f m ∘ T^[i])
  have a : m * h ν (block T f n) ≤ ∑ i ∈ range n, F i + m*(2*m*log (Fintype.card S)) := by
    have s := sum_le_sum fun r (hr : r ∈ range m) => cut hT.measurable ν hf (n := n) (mem_range.mp hr)
    rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul] at s
    refine s.trans (add_le_add_left ?_ _)
    rw [← sum_fiberwise_of_maps_to (s := range n) (t := range m) (g := fun i => i % m)
      fun i _ => mem_range.mpr (Nat.mod_lt i hm)]
    refine sum_le_sum fun r _ => sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
      fun i _ _ => h_nonneg _
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1,hi.2.1⟩
  have b : ∑ i ∈ range n, F i ≤ n * h (orb T ν n) (block T f m) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans (le_of_eq ?_) (h_avg (ν := fun i : Fin n => ν.map T^[i.val]) hn hb)
    exact sum_congr rfl fun i _ => (h_map hb (hT.iterate _).measurable).symm
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_add_div _ _ m0.ne' n0.ne', div_le_div_iff₀ n0 (mul_pos m0 n0)]
  nlinarith [mul_le_mul_of_nonneg_left (a.trans (add_le_add_left b _)) n0.le]

omit [Fintype S] in
/-- On a separated set whose points have different names, `H_ν(ξ_0^n) = ln s_n(ε)`. -/
lemma full (hT : Continuous T) {f : X → S} (hf : Obs f) {ε : ℝ}
    (diam : ∀ x y, f x = f y → dist x y < ε) {n N : ℕ} (hN : 0 < N) (a : Fin N → X)
    (ha : ∀ i j, i ≠ j → ∃ t < n, ε ≤ dist (T^[t] (a i)) (T^[t] (a j))) :
    h (unif a) (block T f n) = log N := by
  have : IsProbabilityMeasure (unif a) := avg_prob hN
  have inj (i j) (e : block T f n (a i) = block T f n (a j)) : i = j := by
    by_contra ne
    obtain ⟨t,l,r⟩ := ha i j ne
    exact r.not_gt (diam _ _ (congrFun e ⟨t,l⟩))
  have hb := obs_block hT.measurable hf n
  refine h_uniform (μ := unif a) ?_
  have mass (i) : p (unif a) (block T f n) (block T f n (a i)) = (N:ℝ)⁻¹ := by
    rw [p, unif, avg_real]
    have mj (j : Fin N) : (Measure.dirac (a j)).real (block T f n ⁻¹' {block T f n (a i)}) =
        if j = i then 1 else 0 := by
      rw [measureReal_def, Measure.dirac_apply' _ (hb _)]
      by_cases e : j = i
      · simp [e]
      · rw [Set.indicator_of_notMem fun h => e (inj j i h)]
        simp [e]
    simp [mj]
  have sub : {x | ¬ p (unif a) (block T f n) (block T f n x) = (N:ℝ)⁻¹} ⊆ (Set.range a)ᶜ := by
    rintro x hx ⟨i,rfl⟩
    exact hx (mass i)
  refine measure_mono_null sub ?_
  simp [unif, avg, Measure.dirac_apply]

/-! ### Step 6 -/

/-- A finite observation whose sets have diameter less than `ε`, and which is constant near all
points outside a null set: the first of finitely many balls with null boundaries. -/
lemma cells [IsProbabilityMeasure μ] {ε : ℝ} (e : 0 < ε) : ∃ (k : ℕ) (f : X → Fin k), Obs f ∧
    (∀ x y, f x = f y → dist x y < ε) ∧ μ {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x} = 0 := by
  have rad (x : X) : ∃ ρ ∈ Set.Ioo (ε/4) (ε/3), μ (frontier (Metric.ball x ρ)) = 0 := by
    have c := Measure.countable_meas_level_set_pos (μ := μ) (g := fun y => dist y x) (by fun_prop)
    have : (Set.Ioo (ε/4) (ε/3) \ {t : ℝ | 0 < μ {y | dist y x = t}}).Nonempty := by
      by_contra no
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at no
      exact (Cardinal.Real.Ioo_countable_iff.not.mpr (by linarith)) (c.mono no)
    obtain ⟨ρ,hρ,z⟩ := this
    exact ⟨ρ,hρ,measure_mono_null Metric.frontier_ball_subset_sphere (not_lt.mp z |>.antisymm bot_le)⟩
  choose ρ hρ null using rad
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => Metric.ball x (ρ x))
    (fun x => Metric.isOpen_ball) fun x _ => Set.mem_iUnion.mpr
      ⟨x,Metric.mem_ball_self (by linarith [(hρ x).1])⟩
  let c (i : Fin #t) : X := t.equivFin.symm i
  let B (i : Fin #t) := Metric.ball (c i) (ρ (c i))
  have cov (x) : {i | x ∈ B i}.Nonempty := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨m,hz⟩ := Set.mem_iUnion.mp hz
    exact ⟨t.equivFin ⟨z,m⟩,by simpa [B, c] using hz⟩
  let f (x : X) : Fin #t := (wellFounded_lt (α := Fin #t)).min _ (cov x)
  have fm (x) : x ∈ B (f x) := (wellFounded_lt (α := Fin #t)).min_mem _ (cov x)
  have fl (x i) (h : x ∈ B i) : f x ≤ i := not_lt.mp
    ((wellFounded_lt (α := Fin #t)).not_lt_min {i | x ∈ B i} h)
  have char (x i) : f x = i ↔ x ∈ B i ∧ ∀ j < i, x ∉ B j := by
    constructor
    · rintro rfl
      exact ⟨fm x,fun j hj h => (fl x j h).not_gt hj⟩
    · rintro ⟨h,l⟩
      exact (fl x i h).antisymm (not_lt.mp fun lt => l _ lt (fm x))
  refine ⟨_,f,fun i => ?_,fun x y h => ?_,?_⟩
  · rw [show f ⁻¹' {i} = B i ∩ ⋂ j, ⋂ (_ : j < i), (B j)ᶜ by ext x; simp [char]]
    exact Metric.isOpen_ball.measurableSet.inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => Metric.isOpen_ball.measurableSet.compl)
  · have a := Metric.mem_ball.mp (fm x)
    have b := Metric.mem_ball.mp (h ▸ fm y : y ∈ B (f x))
    linarith [dist_triangle_right x y (c (f x)), (hρ (c (f x))).2]
  · refine measure_mono_null (t := ⋃ i, frontier (B i)) (fun x hx => ?_)
      (measure_iUnion_null fun i => null _)
    by_contra no
    simp only [Set.mem_iUnion, not_exists] at no
    refine hx ?_
    have ev : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ B i ↔ x ∈ B i := eventually_all.mpr fun i => by
      by_cases h : x ∈ B i
      · filter_upwards [Metric.isOpen_ball.mem_nhds h] with y hy
        exact iff_of_true hy h
      · have : x ∉ closure (B i) := fun hc => no i ⟨hc,fun hi => h (interior_subset hi)⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with y hy
        exact iff_of_false (fun h => hy (subset_closure h)) h
    filter_upwards [ev] with y hy
    rw [char]
    simp only [hy]
    exact (char x _).mp rfl

omit [CompactSpace X] [BorelSpace X] [Fintype S] in
/-- The sets on which `ξ_0^m` is constant have null boundaries, because `μ` is invariant. -/
lemma cells_block (hT : Continuous T) (mp : MeasurePreserving T μ μ) {f : X → S}
    (null : μ {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x} = 0) (m : ℕ) (w : Fin m → S) :
    μ (frontier (block T f m ⁻¹' {w})) = 0 := by
  refine measure_mono_null (t := ⋃ i : Fin m, T^[i.val] ⁻¹' {x | ¬ ∀ᶠ y in 𝓝 x, f y = f x})
    (fun x hx => ?_) (measure_iUnion_null fun i =>
      (mp.iterate i.val).quasiMeasurePreserving.preimage_null null)
  by_contra no
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at no
  have ev : ∀ᶠ y in 𝓝 x, block T f m y = block T f m x := by
    filter_upwards [eventually_all.mpr fun i : Fin m =>
      ((hT.iterate i.val).tendsto x).eventually (no i)] with y hy
    exact funext hy
  by_cases h : block T f m x = w
  · refine hx.2 (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [ev] with y hy using hy.trans h
  · obtain ⟨y,hy,hw⟩ := (mem_closure_iff_frequently.mp hx.1).and_eventually ev |>.exists
    exact h (hw.symm.trans hy)

variable [Nonempty X]

/-- Part (b) (Dinaburg, Goodman): for every `ε > 0` there is an invariant `μ` with
`h_μ(T) ≥ limsup ln s_n(ε) / n`. -/
theorem dinaburg_goodman (hT : Continuous T) {ε : ℝ} (e : 0 < ε) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ growth T ε ≤ hmu μ T := by
  -- step 4
  choose a ha _ using fun n => largest T e n
  have pν (n) : IsProbabilityMeasure (unif (a n)) := avg_prob (sep_pos T e n)
  obtain ⟨x,hx,xt⟩ := exists_seq_tendsto_limsup (f := atTop)
    (u := fun n => ENNReal.ofReal (lrate T ε n))
  obtain ⟨φ,hφ,xφ⟩ := strictMono_subseq_of_tendsto_atTop xt
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (xφ.tendsto_atTop.eventually_gt_atTop 0)
  let u (j : ℕ) := x (φ (j+j₀))
  have uφ : StrictMono u := fun i j l => xφ (by omega : i+j₀ < j+j₀)
  have u0 (j) : 0 < u j := hj₀ _ (Nat.le_add_left _ _)
  have hu : Tendsto (fun j => ENNReal.ofReal (lrate T ε (u j))) atTop (𝓝 (growth T ε)) :=
    hx.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat j₀))
  let κ (j : ℕ) := orb T (unif (a (u j))) (u j)
  have pκ (j) : IsProbabilityMeasure (κ j) := orb_prob hT _ (u0 j)
  obtain ⟨ψ,hψ,μ,pμ,mp,lim⟩ := extract hT κ pκ fun g => by
    refine squeeze_zero_norm (fun j => orb_inv hT _ g) ?_
    exact (tendsto_const_div_atTop_nhds_zero_nat _).comp uφ.tendsto_atTop
  refine ⟨μ,pμ,mp,?_⟩
  -- step 6
  obtain ⟨k,f,hf,diam,null⟩ := cells (μ := μ) e
  have main (m : ℕ) (hm : 0 < m) : growth T ε ≤ ENNReal.ofReal (h μ (block T f m) / m) := by
    have hb := obs_block hT.measurable hf m
    have conv : Tendsto (fun j => h (κ (ψ j)) (block T f m)) atTop (𝓝 (h μ (block T f m))) := by
      simp_rw [h_sum hb]
      exact tendsto_finsetSum _ fun w _ => (continuous_negMulLog.tendsto _).comp
        (null_frontier (fun j => pκ (ψ j)) lim (cells_block hT mp null m w))
    have uψ := uφ.tendsto_atTop.comp hψ.tendsto_atTop
    have r := (conv.div_const (m:ℝ)).add
      ((tendsto_const_div_atTop_nhds_zero_nat (2*m*log (Fintype.card (Fin k)))).comp uψ)
    rw [add_zero] at r
    refine le_of_tendsto_of_tendsto' (hu.comp hψ.tendsto_atTop)
      ((ENNReal.continuous_ofReal.tendsto _).comp r) fun j => ENNReal.ofReal_le_ofReal ?_
    -- step 5
    have c := cuts hT (unif (a (u (ψ j)))) hf hm (u0 (ψ j))
    rw [full hT hf diam (sep_pos T e _) _ (ha _)] at c
    exact c
  have l := (ENNReal.continuous_ofReal.tendsto _).comp (hlimit mp hf)
  have : growth T ε ≤ ENNReal.ofReal (hrate μ T f) := ge_of_tendsto l (by
    filter_upwards [eventually_gt_atTop 0] with m hm using main m hm)
  exact this.trans (le_iSup_of_le (Fin k) (le_iSup_of_le inferInstance
    (le_iSup_of_le f (le_iSup_of_le hf le_rfl))))

/-- There is an invariant measure: represent an invariant mean by Riesz's theorem. -/
theorem invariant_exists (hT : Continuous T) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ := by
  obtain ⟨φ,-,I,hI,-⟩ := Ergodic.InvariantMean.extractMean ⟨T,hT⟩ id tendsto_id
    fun _ => Classical.arbitrary X
  obtain ⟨μ,a,b,-⟩ := IntervalAndLattices.Correspondence.represent ⟨T,hT⟩ I hI
  exact ⟨μ,a,b⟩

/-- top.dynamics.variational-principle.proof. For a continuous map `T` of a nonempty compact metric
space there is an invariant Borel probability measure, `h(T)` is the supremum of the entropies
`h_μ(T)` over all of them, and (a) and (b) hold. -/
theorem cert (hT : Continuous T) :
    (∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ) ∧
    htop T = (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ), hmu μ T) ∧
    (∀ μ : Measure X, IsProbabilityMeasure μ → MeasurePreserving T μ μ → hmu μ T ≤ htop T) ∧
    ∀ ε > 0, ∃ μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
      limsup (fun n : ℕ => ENNReal.ofReal (log (sep T ε n) / n)) atTop ≤ hmu μ T := by
  refine ⟨invariant_exists hT,le_antisymm (iSup_le fun ε => ?_)
    (iSup_le fun μ => iSup_le fun hμ => ?_),fun μ pr mp => goodwyn mp,fun ε e => dinaburg_goodman hT e⟩
  · obtain ⟨μ,pr,mp,le⟩ := dinaburg_goodman hT ε.2
    exact le.trans (le_iSup_of_le μ (le_iSup_of_le ⟨pr,mp⟩ le_rfl))
  · have := hμ.1
    exact goodwyn hμ.2
end Arche.Lessons.EntropyPrinciple.VariationalPrinciple
