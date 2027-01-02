import Arche.Lessons.Next.N12Walks.Tilted

/-!
# The visits to a height before the first return

A fair walk visits every height `k ≠ 0` on average once before it comes home for the first time.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.OneVisit
open MeasureTheory ProbabilityTheory Set Filter Topology Cut Line
open scoped ENNReal
open Arche.Lessons.FiniteChance.Ruin (Game)

/-- The walk from `x` does not come to `0` at the times `1, …, n`. -/
def Away (x : ℤ) (w : ℕ → ℤ) (n : ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ n → x + S w i ≠ 0

/-- The times `n ≥ 1` at which the walk from `x` is at `k`, before it is at `0`. -/
def Times (k x : ℤ) (w : ℕ → ℤ) : Set ℕ := {n | 1 ≤ n ∧ x + S w n = k ∧ Away x w n}

/-- The law of the steps of a fair walk. -/
abbrev Q : Measure (ℕ → ℤ) := seq (coin (1 / 2))

instance : IsProbabilityMeasure (coin (1 / 2)) := coin_prob (by norm_num) (by norm_num)

/-- The walk from `x` is at `k` at some time `n ≥ 1` before it is at `0`. -/
def Again (k x : ℤ) : Set (ℕ → ℤ) := {w | (Times k x w).Nonempty}

/-! ## Steps 1 and 2: getting there and staying there -/

/-- After the first step the walk has to reach `k` before `0`. -/
lemma again_step {k x z : ℤ} {w : ℕ → ℤ} (hw : w 0 = z) :
    w ∈ Again k x ↔ later 1 w ∈ Reach k {0} (x + z) := by
  have key (i : ℕ) : x + S w (i + 1) = x + z + S (later 1 w) i := by rw [S_succ, hw, add_assoc]
  constructor
  · rintro ⟨n, hn, e, a⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨n, by rw [← key, e], fun i hi => ?_⟩
    rw [← key]; exact a (i + 1) (by omega) (by omega)
  · rintro ⟨n, e, a⟩
    refine ⟨n + 1, by omega, by rw [key, e], fun i h1 hi => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [key]; exact a i (by omega)

/-- The event `n ∈ Times k x`. -/
lemma early_times (k x : ℤ) (n : ℕ) : Early n {w | n ∈ Times k x w} := by
  have same {w w' : ℕ → ℤ} {m i : ℕ} (h : ∀ i < m, w i = w' i) (hi : i ≤ m) : S w i = S w' i :=
    Finset.sum_congr rfl fun j hj => h j ((Finset.mem_range.1 hj).trans_le hi)
  constructor
  · have : {w | n ∈ Times k x w} = {_w | 1 ≤ n} ∩ ({w | x + S w n ∈ ({k} : Set ℤ)} ∩
        ⋂ i, ⋂ _ : 1 ≤ i, ⋂ _ : i ≤ n, {w | x + S w i ∈ ({0}ᶜ : Set ℤ)}) := by
      ext w; simp [Times, Away]
    rw [this]
    exact (MeasurableSet.const _).inter ((measurable_at x _ n).inter (.iInter fun i =>
      .iInter fun _ => .iInter fun _ => measurable_at x _ i))
  · rintro w w' h ⟨hn, e, a⟩
    refine ⟨hn, by rw [← same h le_rfl, e], fun i h1 hi => ?_⟩
    rw [← same h hi]; exact a i h1 hi

lemma again_eq (k x : ℤ) : Again k x = ⋃ n, {w | n ∈ Times k x w} := by
  ext w; simp [Again, Set.Nonempty]

lemma measurable_again (k x : ℤ) : MeasurableSet (Again k x) :=
  again_eq k x ▸ .iUnion fun n => (early_times k x n).1

lemma half_step (k x : ℤ) :
    Q.real (Again k x) = 1 / 2 * G (1 / 2) k {0} (x + 1) + 1 / 2 * G (1 / 2) k {0} (x - 1) := by
  have := first_step (p := 1 / 2) (by norm_num) (by norm_num) (measurable_again k x)
    (measurable_reach k {0} (x + 1)) (measurable_reach k {0} (x + -1))
    (fun w e => again_step e) (fun w e => again_step e)
  rw [this, ← sub_eq_add_neg]
  norm_num [G]

/-- From below `0` a height above `0` is not reached before `0`. -/
lemma below {k : ℤ} (hk : 0 < k) {x : ℤ} (hx : x ≤ 0) : G (1 / 2) k {0} x = 0 := by
  have z (t : ℕ) : g (1 / 2) k {0} t x = 0 := by
    induction t generalizing x with
    | zero => exact g_zero _ _ (by omega)
    | succ t ih =>
      by_cases e : x = 0
      · exact g_avoid _ _ (by simp [e]) _
      · rw [g_succ (by norm_num) (by norm_num) (by omega) (by simpa using e), ih (by omega),
          ih (by omega)]
        norm_num
  exact tendsto_nhds_unique (g_limit (by norm_num) (by norm_num) _ _ _)
    (tendsto_const_nhds.congr fun t => (z t).symm)

/-- From `k + 1` the fair walk comes down to `k` almost surely, and it is not at `0` before. -/
lemma above {k : ℤ} (hk : 0 < k) : G (1 / 2) k {0} (k + 1) = 1 := by
  have same (t : ℕ) (x : ℤ) (hx : 0 ≤ x) : g (1 / 2) k {0} t (k + x) = g (1 / 2) 0 ∅ t x := by
    induction t generalizing x with
    | zero =>
      rcases hx.eq_or_lt with rfl | pos
      · rw [add_zero, g_here (by norm_num) (by norm_num) (by simp only [mem_singleton_iff]; omega),
          g_here (by norm_num) (by norm_num) (notMem_empty _)]
      · rw [g_zero _ _ (by omega), g_zero _ _ (by omega)]
    | succ t ih =>
      rcases hx.eq_or_lt with rfl | pos
      · rw [add_zero, g_here (by norm_num) (by norm_num) (by simp only [mem_singleton_iff]; omega),
          g_here (by norm_num) (by norm_num) (notMem_empty _)]
      · rw [g_succ (by norm_num) (by norm_num) (by omega) (by simp only [mem_singleton_iff]; omega),
          g_succ (by norm_num) (by norm_num) (by omega) (notMem_empty _), add_assoc, add_sub_assoc,
          ih _ (by omega), ih _ (by omega)]
  have lim := (g_limit (p := 1 / 2) (by norm_num) (by norm_num) 0 ∅ 1).congr
    fun t => (same t 1 (by norm_num)).symm
  rw [tendsto_nhds_unique (g_limit (by norm_num) (by norm_num) _ _ _) lim,
    Tilted.down (by norm_num) (by norm_num)]
  norm_num

/-- Of the heights `0` and `k` a fair walk from `x` reaches `k` first with the chance `x/k`. -/
lemma ruin {k : ℕ} (hk : 0 < k) (x : ℕ) (hx : x ≤ k) :
    G (1 / 2) k {0} x = x / k ∧ G (1 / 2) 0 {(k : ℤ)} x = 1 - x / k := by
  let R : Game := ⟨k, 1 / 2, hk, by norm_num, by norm_num⟩
  have e : R.h x = x / k := ((R.byEquations x hx).2.2.2.1 rfl).1
  exact ⟨e ▸ G_win R x hx, e ▸ G_lose R x hx⟩

/-- Part (a). -/
lemma there {k : ℕ} (hk : 0 < k) : Q.real (Again k 0) = 1 / (2 * k) := by
  have r := (ruin hk 1 hk).1
  rw [Nat.cast_one, Nat.cast_one] at r
  rw [half_step, zero_add, r, below (by omega) (by norm_num)]
  field_simp; ring

/-- Part (b). The walk is not at `k` again before `0` if it steps to `k - 1` and then reaches `0`
before `k`. -/
lemma stay {k : ℕ} (hk : 0 < k) : Q.real (Again k k) = 1 - 1 / (2 * k) := by
  have r := ruin hk (k - 1) (by omega)
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have c : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  rw [c] at r
  -- almost surely one of the two is reached
  have rest : G (1 / 2) k {0} ((k : ℤ) - 1) = 1 - G (1 / 2) 0 {(k : ℤ)} ((k : ℤ) - 1) := by
    rw [r.1, r.2]; ring
  rw [half_step, above (by omega), rest, r.2, Nat.cast_sub hk]
  field_simp; push_cast; ring

/-! ## Step 3: the number of visits -/

/-- `n` is the first of the times. -/
def First (k x : ℤ) (n : ℕ) : Set (ℕ → ℤ) := {w | n ∈ Times k x w ∧ ∀ i < n, i ∉ Times k x w}

lemma early_first (k x : ℤ) (n : ℕ) : Early n (First k x n) := by
  constructor
  · have : First k x n = {w | n ∈ Times k x w} ∩ ⋂ i, ⋂ _ : i < n, {w | i ∈ Times k x w}ᶜ := by
      ext w; simp [First]
    rw [this]
    exact (early_times k x n).1.inter (.iInter fun i => .iInter fun _ => (early_times k x i).1.compl)
  · rintro w w' h ⟨a, b⟩
    exact ⟨(early_times k x n).2 w w' h a, fun i hi c =>
      b i hi ((early_times k x i).2 w' w (fun j hj => (h j (hj.trans hi)).symm) c)⟩

lemma again_first (k x : ℤ) : Again k x = ⋃ n, First k x n := by
  classical
  ext w
  simp only [mem_iUnion]
  exact ⟨fun h => ⟨Nat.find h, Nat.find_spec h, fun i hi => Nat.find_min h hi⟩,
    fun ⟨n, h, _⟩ => ⟨n, h⟩⟩

lemma first_disjoint (k x : ℤ) : Pairwise (Function.onFun Disjoint (First k x)) := by
  refine fun i j ne => disjoint_left.2 fun w a b => ?_
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact b.2 i lt a.1
  · exact a.2 j gt b.1

/-- At the first visit to `k` the walk begins afresh from `k`. -/
lemma times_first {k x : ℤ} {n : ℕ} {w : ℕ → ℤ} (h : w ∈ First k x n) :
    (Times k x w).encard = (Times k k (later n w)).encard + 1 := by
  obtain ⟨⟨hn, e, a⟩, b⟩ := h
  have shift (i : ℕ) : x + S w (n + i) = k + S (later n w) i := by rw [S_add, ← add_assoc, e]
  have : Times k x w = insert n ((fun i => n + i) '' Times k k (later n w)) := by
    ext m
    simp only [mem_insert_iff, mem_image]
    constructor
    · intro hm
      rcases lt_trichotomy m n with lt | rfl | gt
      · exact absurd hm (b m lt)
      · exact .inl rfl
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt gt
        refine .inr ⟨i + 1, ⟨by omega, by rw [← shift]; exact hm.2.1, fun j h1 hj => ?_⟩, by omega⟩
        rw [← shift]; exact hm.2.2 _ (by omega) (by omega)
    · rintro (rfl | ⟨i, ⟨hi, f, c⟩, rfl⟩)
      · exact ⟨hn, e, a⟩
      · refine ⟨by omega, by rw [shift, f], fun j h1 hj => ?_⟩
        rcases le_or_gt j n with le | gt
        · exact a j h1 le
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt gt
          rw [add_assoc, shift]; exact c _ (by omega) (by omega)
  rw [this, encard_insert_of_notMem, (add_right_injective n).encard_image]
  rintro ⟨i, hi, f⟩
  have := hi.1
  simp only at f; omega

/-- At least `m` visits. -/
def Many (k x : ℤ) (m : ℕ) : Set (ℕ → ℤ) := {w | (m : ℕ∞) ≤ (Times k x w).encard}

lemma many_succ (k x : ℤ) (m : ℕ) :
    Many k x (m + 1) = ⋃ n, (First k x n ∩ later n ⁻¹' Many k k m) := by
  have step {n : ℕ} {w : ℕ → ℤ} (h : w ∈ First k x n) :
      w ∈ Many k x (m + 1) ↔ later n w ∈ Many k k m := by
    simp only [Many, mem_ofPred_eq, times_first h, Nat.cast_add, Nat.cast_one]
    exact ENat.add_le_add_iff_right ENat.one_ne_top
  ext w
  simp only [mem_iUnion]
  constructor
  · intro h
    have : w ∈ Again k x := by
      have h' : ((m + 1 : ℕ) : ℕ∞) ≤ (Times k x w).encard := h
      exact one_le_encard_iff_nonempty.1 (le_trans (by exact_mod_cast Nat.le_add_left 1 m) h')
    rw [again_first] at this
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    exact ⟨n, hn, (step hn).1 h⟩
  · rintro ⟨n, hn, h⟩
    exact (step hn).2 h

lemma measurable_many (k x : ℤ) (m : ℕ) : MeasurableSet (Many k x m) := by
  induction m generalizing x with
  | zero => simp [Many]
  | succ m ih =>
    rw [many_succ]
    exact .iUnion fun n => (early_first k x n).1.inter (measurable_later n (ih k))

lemma chance_succ (k x : ℤ) (m : ℕ) : Q (Many k x (m + 1)) = Q (Again k x) * Q (Many k k m) := by
  rw [many_succ, measure_iUnion
    (fun i j ne => (first_disjoint k x ne).mono inter_subset_left inter_subset_left)
    fun n => (early_first k x n).1.inter (measurable_later n (measurable_many k k m))]
  rw [tsum_congr fun n => cut (coin (1 / 2)) (early_first k x n) (measurable_many k k m),
    ENNReal.tsum_mul_right, again_first,
    measure_iUnion (first_disjoint k x) fun n => (early_first k x n).1]

/-- The chance of at least `m + 1` visits. -/
lemma many (k : ℤ) (m : ℕ) : Q (Many k 0 (m + 1)) = Q (Again k 0) * Q (Again k k) ^ m := by
  have loop (m : ℕ) : Q (Many k k m) = Q (Again k k) ^ m := by
    induction m with
    | zero => simp [Many]
    | succ m ih => rw [chance_succ, ih, pow_succ']
  rw [chance_succ, loop]

/-- A number is the sum over `m ≥ 1` of `1` for `m` at most this number. -/
lemma as_sum (v : ℕ∞) : (v : ℝ≥0∞) = ∑' m : ℕ, {m : ℕ | ((m + 1 : ℕ) : ℕ∞) ≤ v}.indicator 1 m := by
  have : {m : ℕ | ((m + 1 : ℕ) : ℕ∞) ≤ v}.encard = v := by
    induction v using ENat.recTopCoe with
    | top => simp
    | coe N =>
      have : {m : ℕ | ((m + 1 : ℕ) : ℕ∞) ≤ N} = (Finset.range N : Set ℕ) := by
        ext m; simp only [mem_ofPred_eq, Nat.cast_le, Finset.coe_range, mem_Iio]; omega
      rw [this, encard_coe_eq_coe_finsetCard]; simp
  conv_lhs => rw [← this, ← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
  rfl

lemma visits_eq (k : ℤ) (w : ℕ → ℤ) : ((Times k 0 w).encard : ℝ≥0∞) =
    ∑' m : ℕ, (Many k 0 (m + 1)).indicator 1 w := as_sum _

/-- Part (c): the sum over `m` is `1`. -/
lemma mean_one {k : ℕ} (hk : 0 < k) : ∫⁻ w, ((Times k 0 w).encard : ℝ≥0∞) ∂Q = 1 := by
  simp_rw [visits_eq]
  rw [lintegral_tsum fun m => (measurable_one.indicator (measurable_many _ _ _)).aemeasurable]
  simp_rw [lintegral_indicator_one (measurable_many _ _ _), many]
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have le : (1 : ℝ) / (2 * k) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ofReal_measureReal (μ := Q) (s := Again k 0),
    ← ofReal_measureReal (μ := Q) (s := Again k k), there hk, stay hk, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel, ENNReal.ofReal_one]
  exact ENNReal.mul_inv_cancel (by simp [hk]) ENNReal.ofReal_ne_top

/-! ## Step 4: the time -/

/-- The time of the first return, `∞` if there is none. -/
def firstReturn (w : ℕ → ℤ) : ℕ∞ := ⨅ (n : ℕ) (_ : 1 ≤ n ∧ S w n = 0), (n : ℕ∞)

/-- The time until the first return is the number of the times before it. -/
lemma time_eq (w : ℕ → ℤ) : firstReturn w = {n | Away 0 w n}.encard := by
  classical
  by_cases h : ∃ n, 1 ≤ n ∧ S w n = 0
  · have s := Nat.find_spec h
    have : {n | Away 0 w n} = (Finset.range (Nat.find h) : Set ℕ) := by
      ext n
      simp only [Away, zero_add, mem_ofPred_eq, Finset.coe_range, mem_Iio]
      constructor
      · intro a; by_contra c; exact a _ s.1 (not_lt.1 c) s.2
      · exact fun lt i h1 hi e => Nat.find_min h (lt_of_le_of_lt hi lt) ⟨h1, e⟩
    rw [this, encard_coe_eq_coe_finsetCard, Finset.card_range]
    refine le_antisymm (iInf₂_le (f := fun (n : ℕ) (_ : 1 ≤ n ∧ S w n = 0) => (n : ℕ∞)) _ s)
      (le_iInf₂ fun n hn => ?_)
    exact_mod_cast Nat.find_min' h hn
  · have : {n | Away 0 w n} = univ := eq_univ_of_forall fun n i h1 _ e =>
      h ⟨i, h1, by simpa using e⟩
    rw [this, encard_univ, ENat.card_eq_top_of_infinite, firstReturn]
    push Not at h
    simp only [iInf_eq_top]
    exact fun n hn => absurd hn.2 (h n hn.1)

/-- At the time `0` the walk is at `0`, and at each other time before the return it is at some
`k ≠ 0`. -/
lemma time_sum (w : ℕ → ℤ) : (firstReturn w : ℝ≥0∞) =
    1 + ∑' k : ℤ, if k = 0 then 0 else ((Times k 0 w).encard : ℝ≥0∞) := by
  have count (s : Set ℕ) : (s.encard : ℝ≥0∞) = ∑' n, s.indicator 1 n := by
    rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => (1 : ℝ≥0∞)]; rfl
  have inner (k : ℤ) : (if k = 0 then 0 else ((Times k 0 w).encard : ℝ≥0∞)) =
      ∑' n : ℕ, if S w (n + 1) = k then {n | Away 0 w (n + 1)}.indicator 1 n else 0 := by
    split_ifs with h
    · refine (tsum_eq_zero_iff.2 fun n => ?_).symm
      split_ifs with e
      · refine indicator_of_notMem (fun a : Away 0 w (n + 1) => ?_) _
        exact a (n + 1) (by omega) le_rfl (by rw [e, h, zero_add])
      · rfl
    · rw [count, tsum_eq_zero_add' CompleteLattice.summable,
        indicator_of_notMem (fun a => by have := a.1; omega), zero_add]
      refine tsum_congr fun n => ?_
      by_cases e : S w (n + 1) = k <;> by_cases a : Away 0 w (n + 1) <;>
        simp [Times, e, a]
  simp_rw [inner]
  rw [tsum_comm, time_eq, count, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · exact indicator_of_mem (fun i h1 hi => by omega) _
  · refine tsum_congr fun n => ?_
    rw [tsum_ite_eq']; rfl

/-- Infinitely many ones. -/
lemma ones : ∑' k : ℤ, (if k = 0 then 0 else 1 : ℝ≥0∞) = ∞ := by
  have e : (fun k : ℤ => (if k = 0 then 0 else 1 : ℝ≥0∞)) = ({0}ᶜ : Set ℤ).indicator fun _ => 1 := by
    ext k; by_cases h : k = 0 <;> simp [h]
  rw [e, ← tsum_subtype, ENNReal.tsum_set_one,
    encard_eq_top_iff.2 (finite_singleton (0 : ℤ)).infinite_compl]
  rfl

section walk
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : ℕ → Ω → ℤ}

lemma measurable_visits (k : ℤ) : Measurable fun w => ((Times k 0 w).encard : ℝ≥0∞) := by
  simp_rw [visits_eq]
  exact Measurable.tsum fun m => measurable_one.indicator (measurable_many _ _ _)

/-- Parts (a), (b) and (c) for any walk and `k > 0`. -/
lemma positive (H : Steps μ s (1 / 2)) {k : ℕ} (hk : 0 < k) :
    μ.real {ω | (fun i => s i ω) ∈ Again k 0} = 1 / (2 * k) ∧
    μ.real {ω | (fun i => s i ω) ∈ Again k k} = 1 - 1 / (2 * k) ∧
    (∀ m, μ.real {ω | (fun i => s i ω) ∈ Many k 0 (m + 1)} =
      1 / (2 * k) * (1 - 1 / (2 * k)) ^ m) ∧
    ∫⁻ ω, ((Times k 0 fun i => s i ω).encard : ℝ≥0∞) ∂μ = 1 := by
  refine ⟨?_, ?_, fun m => ?_, ?_⟩
  · rw [measureReal_def, H.chance (measurable_again _ _)]; exact there hk
  · rw [measureReal_def, H.chance (measurable_again _ _)]; exact stay hk
  · rw [measureReal_def, H.chance (measurable_many _ _ _), many, ENNReal.toReal_mul,
      ENNReal.toReal_pow]
    exact congrArg₂ (· * · ^ m) (there hk) (stay hk)
  · have e := lintegral_map (μ := μ) (measurable_visits k) (Measurable.of_eval H.meas)
    rw [law (coin (1 / 2)) H.meas H.indep H.step_law] at e
    exact e.symm.trans (mean_one hk)

omit [IsProbabilityMeasure μ] in
lemma fair_neg (H : Steps μ s (1 / 2)) : Steps μ (fun i ω => -s i ω) (1 / 2) := by
  have := H.neg; norm_num at this; norm_num; exact this

lemma times_neg (k x : ℤ) (w : ℕ → ℤ) : Times (-k) (-x) (fun i => -w i) = Times k x w := by
  ext n
  simp only [Times, Away, S_neg, mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr (by omega) (forall₃_congr fun i _ _ => by omega)

/-- The same for every `k ≠ 0`, by symmetry. -/
lemma nonzero (H : Steps μ s (1 / 2)) {k : ℤ} (hk : k ≠ 0) :
    μ.real {ω | (fun i => s i ω) ∈ Again k 0} = 1 / (2 * |(k : ℝ)|) ∧
    μ.real {ω | (fun i => s i ω) ∈ Again k k} = 1 - 1 / (2 * |(k : ℝ)|) ∧
    (∀ m, μ.real {ω | (fun i => s i ω) ∈ Many k 0 (m + 1)} =
      1 / (2 * |(k : ℝ)|) * (1 - 1 / (2 * |(k : ℝ)|)) ^ m) ∧
    ∫⁻ ω, ((Times k 0 fun i => s i ω).encard : ℝ≥0∞) ∂μ = 1 := by
  rcases lt_or_gt_of_ne hk with lt | gt
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    have P := positive (fair_neg H) (k := n) (by omega)
    have a : |(k : ℝ)| = n := by
      rw [abs_of_neg (by exact_mod_cast lt)]; exact_mod_cast hn
    have t0 (w : ℕ → ℤ) : Times (n : ℤ) 0 (fun i => -w i) = Times k 0 w := by
      rw [← hn]; simpa using times_neg k 0 w
    have t1 (w : ℕ → ℤ) : Times (n : ℤ) n (fun i => -w i) = Times k k w := by
      rw [← hn]; exact times_neg k k w
    simp only [Again, Many, mem_ofPred_eq, t0, t1] at P
    rw [a]; exact P
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le gt.le
    have a : |((n : ℤ) : ℝ)| = n := by simp
    rw [a]; exact positive H (by omega)

/-- `x.prob.walks.one-visit.solution`. The steps are independent, each `1` or `-1` with the chance
`1/2`, on any probability space, and `k ≠ 0`. (a) The walk from `0` visits `k` before it returns to
`0`. (b) The walk from `k` is at `k` again before it reaches `0`. (c) `V` is the number of visits to
`k` before the first return. (d) `firstReturn` is the time of the first return. -/
theorem one_visit (H : Steps μ s (1 / 2)) :
    (∀ k : ℤ, k ≠ 0 →
      let X : ℕ → Ω → ℤ := fun n ω => ∑ i ∈ Finset.range n, s i ω
      let V : Ω → ℕ∞ := fun ω => {n | X n ω = k ∧ ∀ i, 1 ≤ i → i ≤ n → X i ω ≠ 0}.encard
      μ.real {ω | ∃ n, X n ω = k ∧ ∀ i, 1 ≤ i → i ≤ n → X i ω ≠ 0} = 1 / (2 * |(k : ℝ)|) ∧
      μ.real {ω | ∃ n, 1 ≤ n ∧ k + X n ω = k ∧ ∀ i, 1 ≤ i → i ≤ n → k + X i ω ≠ 0} =
        1 - 1 / (2 * |(k : ℝ)|) ∧
      (∀ m : ℕ, 1 ≤ m → μ.real {ω | (m : ℕ∞) ≤ V ω} =
        1 / (2 * |(k : ℝ)|) * (1 - 1 / (2 * |(k : ℝ)|)) ^ (m - 1)) ∧
      ∫⁻ ω, (V ω : ℝ≥0∞) ∂μ = 1) ∧
    (∀ᵐ ω ∂μ, ∃ n, 1 ≤ n ∧ ∑ i ∈ Finset.range n, s i ω = 0) ∧
    (∀ ω, (firstReturn (fun i => s i ω) : ℝ≥0∞) = 1 + ∑' k : ℤ, if k = 0 then 0 else
      ({n | ∑ i ∈ Finset.range n, s i ω = k ∧
        ∀ i, 1 ≤ i → i ≤ n → ∑ j ∈ Finset.range i, s j ω ≠ 0}.encard : ℝ≥0∞)) ∧
    ∫⁻ ω, (firstReturn (fun i => s i ω) : ℝ≥0∞) ∂μ = ∞ := by
  have same (k : ℤ) (hk : k ≠ 0) (ω : Ω) : {n | ∑ i ∈ Finset.range n, s i ω = k ∧
      ∀ i, 1 ≤ i → i ≤ n → ∑ j ∈ Finset.range i, s j ω ≠ 0} = Times k 0 fun i => s i ω := by
    ext n
    simp only [Times, Away, zero_add, mem_ofPred_eq]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    by_contra c
    obtain rfl : n = 0 := by omega
    exact hk (by simpa using h.1.symm)
  have sum (ω : Ω) : (firstReturn (fun i => s i ω) : ℝ≥0∞) = 1 + ∑' k : ℤ, if k = 0 then 0 else
      ({n | ∑ i ∈ Finset.range n, s i ω = k ∧
        ∀ i, 1 ≤ i → i ≤ n → ∑ j ∈ Finset.range i, s j ω ≠ 0}.encard : ℝ≥0∞) := by
    rw [time_sum]
    congr 1
    refine tsum_congr fun k => ?_
    split_ifs with h
    · rfl
    · rw [same k h ω]
  refine ⟨fun k hk => ?_, ?_, sum, ?_⟩
  · intro X V
    obtain ⟨a, b, c, d⟩ := nonzero H hk
    have hV (ω : Ω) : V ω = (Times k 0 fun i => s i ω).encard := congrArg encard (same k hk ω)
    refine ⟨?_, b, fun m hm => ?_, ?_⟩
    · rw [← a]
      congr 1; ext ω
      exact iff_of_eq (congrArg Set.Nonempty (same k hk ω))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [Nat.add_sub_cancel, ← c m]
      simp only [hV]; rfl
    · simp only [hV]; exact d
  · have r := Tilted.returns H (by norm_num) (by norm_num)
    have m : MeasurableSet {ω | ∃ n, 1 ≤ n ∧ ∑ i ∈ Finset.range n, s i ω = 0} :=
      (Measurable.of_eval H.meas) Tilted.measurable_back
    refine (prob_compl_eq_zero_iff m).2 ?_
    rw [← ofReal_measureReal (μ := μ), r]; norm_num
  · simp_rw [time_sum]
    have m (k : ℤ) : Measurable fun ω =>
        if k = 0 then 0 else ((Times k 0 fun i => s i ω).encard : ℝ≥0∞) := by
      split_ifs
      · exact measurable_const
      · exact (measurable_visits k).comp (Measurable.of_eval H.meas)
    rw [lintegral_add_left measurable_const, lintegral_tsum fun k => (m k).aemeasurable]
    have one (k : ℤ) : ∫⁻ ω, (if k = 0 then 0 else ((Times k 0 fun i => s i ω).encard : ℝ≥0∞)) ∂μ =
        if k = 0 then 0 else 1 := by
      split_ifs with h
      · simp
      · exact (nonzero H h).2.2.2
    simp_rw [one]
    refine ENNReal.add_eq_top.2 (.inr (top_unique ?_))
    exact ones.ge

end walk

end Arche.Lessons.Next.N12Walks.OneVisit
