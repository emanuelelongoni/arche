import Arche.Lessons.Next.N12Averages.Bounded
import Arche.Lessons.Next.N12Chance.Waiting

/-!
# All shares settle, the average does not

The variables and the terms of a sequence are numbered from `0`: `a i` is the number `a_{i+1}` of
the prose.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.SharesSettle
open _root_.MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.Next.N12Averages.Shared (S)
open Arche.Lessons.Next.N12Averages.Bounded (bounded)
open Arche.Lessons.Next.N12Chance

/-- The share of the numbers `k` among the first `n` terms. -/
def share (a : ℕ → ℕ) (n k : ℕ) : ℝ := (((Finset.range n).filter fun i => a i = k).card : ℝ) / n

/-- The average of the first `n` terms. -/
def average (a : ℕ → ℕ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, (a i : ℝ)) / n

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent variables with `P(N_i = k) = 1 / (k (k + 1))` for `k ≥ 1`. -/
structure Waits (P : Measure Ω) (N : ℕ → Ω → ℕ) : Prop where
  meas : ∀ i, Measurable (N i)
  indep : iIndepFun N P
  law : ∀ i k, 1 ≤ k → P.real {ω | N i ω = k} = 1 / ((k : ℝ) * (k + 1))

variable {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ → Ω → ℕ}

/-! ## Step 1: part (a) -/

lemma shares (h : Waits P N) :
    ∀ᵐ ω ∂P, ∀ k, 1 ≤ k →
      Tendsto (fun n => share (fun i => N i ω) n k) atTop (𝓝 (1 / ((k : ℝ) * (k + 1)))) := by
  refine ae_all_iff.2 fun k => ?_
  by_cases hk : 1 ≤ k
  swap
  · exact ae_of_all _ fun _ c => absurd c hk
  -- `1` if `N_i = k`, and `0` otherwise
  let f : ℕ → ℝ := fun j => if j = k then 1 else 0
  have mf : Measurable f := measurable_of_countable f
  have mean (i : ℕ) : ∫ ω, f (N i ω) ∂P = 1 / ((k : ℝ) * (k + 1)) := by
    have e : (fun ω => f (N i ω)) = {ω | N i ω = k}.indicator fun _ => (1 : ℝ) := by
      funext ω; simp [f, indicator_apply]
    have ms : MeasurableSet {ω | N i ω = k} := h.meas i (measurableSet_singleton k)
    rw [e, integral_indicator_const _ ms, h.law i k hk]
    simp
  filter_upwards [bounded P (fun i ω => f (N i ω)) _ 1 (fun i => mf.comp (h.meas i))
    (fun i j ij => (h.indep.indepFun ij).comp mf mf) mean
    (fun i ω => by by_cases c : N i ω = k <;> simp [f, c])] with ω hω _
  refine hω.congr fun n => ?_
  simp [S, share, f, Finset.sum_boole]

/-! ## Step 2: part (b) -/

/-- `1 + 1/2 + ⋯ + 1/m`. -/
def h' (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)

lemma tendsto_h' : Tendsto h' atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- `∑_{k ≥ j} (1/k - 1/(k+1)) = 1/j`. -/
lemma telescope {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun r : ℕ => 1 / (((j + r : ℕ) : ℝ) * ((j + r : ℕ) + 1))) (1 / (j : ℝ)) := by
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  rw [hasSum_iff_tendsto_nat_of_nonneg fun r => by positivity]
  have part (n : ℕ) : ∑ r ∈ Finset.range n, 1 / (((j + r : ℕ) : ℝ) * ((j + r : ℕ) + 1)) =
      1 / (j : ℝ) - 1 / ((n : ℝ) + j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp_rw [part]
  have z : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + j)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa using z.const_sub (1 / (j : ℝ))

omit [IsProbabilityMeasure P] in
/-- A sum over the values of `N_i`. -/
lemma by_values (h : Waits P N) (i : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ ω, g (N i ω) ∂P = ∑' k, g k * P {ω | N i ω = k} := by
  rw [← lintegral_map (measurable_of_countable g) (h.meas i), lintegral_countable']
  exact tsum_congr fun k => by rw [Measure.map_apply (h.meas i) (measurableSet_singleton k)]; rfl

/-- The law of `N_i` is a countable probability space. -/
def law (h : Waits P N) (i : ℕ) : Waiting.Space ℕ where
  w k := P {ω | N i ω = k}
  total := by simpa using (by_values h i fun _ => 1).symm

/-- `P(N_i ≥ j) = 1/j`. -/
lemma at_least (h : Waits P N) (i : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Waiting.P (law h i) {k | j ≤ k} = ENNReal.ofReal (1 / (j : ℝ)) := by
  have e : Waiting.P (law h i) {k | j ≤ k} = ∑' r, P {ω | N i ω = j + r} := by
    rw [← Waiting.sum_from (fun k => P {ω | N i ω = k}) j]
    exact tsum_congr fun k => by simp [indicator_apply, law]
  have t := telescope hj
  rw [e, ← t.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) t.summable]
  refine tsum_congr fun r => ?_
  rw [← h.law i (j + r) (by omega), ofReal_measureReal (measure_ne_top P _)]

/-- The mean of `min(N_i, m)` is `1 + 1/2 + ⋯ + 1/m`, the sum of the chances of a value of at
least `j`. -/
lemma mean_min (h : Waits P N) (i m : ℕ) : ∫ ω, ((min (N i ω) m : ℕ) : ℝ) ∂P = h' m := by
  have a : ∫⁻ ω, ((min (N i ω) m : ℕ) : ℝ≥0∞) ∂P = ENNReal.ofReal (h' m) := by
    have s := (Waiting.tail_sum (law h i) fun k => min k m).1
    have l : Waiting.mean (law h i) (fun k => ((min k m : ℕ) : ℝ≥0∞)) =
        ∫⁻ ω, ((min (N i ω) m : ℕ) : ℝ≥0∞) ∂P :=
      (by_values h i fun k => ((min k m : ℕ) : ℝ≥0∞)).symm
    rw [← l, s, tsum_eq_sum (s := Finset.range m), h',
      ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have e : {k : ℕ | j + 1 ≤ min k m} = {k | j + 1 ≤ k} := by
        ext k; simp only [mem_ofPred_eq]; omega
      rw [e, at_least h i (Nat.le_add_left 1 j)]
      push_cast; rfl
    · intro j hj
      have hj : m ≤ j := by simpa using hj
      have e : {k : ℕ | j + 1 ≤ min k m} = ∅ :=
        eq_empty_of_forall_notMem fun k hk => by
          have hk : j + 1 ≤ min k m := hk
          omega
      rw [e]; simp [Waiting.P]
  have mm : Measurable fun ω => ((min (N i ω) m : ℕ) : ℝ≥0∞) :=
    (measurable_of_countable fun k : ℕ => ((min k m : ℕ) : ℝ≥0∞)).comp (h.meas i)
  have r := integral_toReal (μ := P) mm.aemeasurable (ae_of_all _ fun ω => ENNReal.natCast_lt_top _)
  simp only [ENNReal.toReal_natCast] at r
  have pos : 0 ≤ h' m := Finset.sum_nonneg fun j _ => by positivity
  rw [r, a, ENNReal.toReal_ofReal pos]

/-- Part (b). -/
lemma averages (h : Waits P N) :
    ∀ᵐ ω ∂P, Tendsto (average fun i => N i ω) atTop atTop := by
  -- the averages of the variables that are cut off, for all `m` at once
  have cut : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (average fun i => min (N i ω) m) atTop (𝓝 (h' m)) := by
    refine ae_all_iff.2 fun m => ?_
    have mf : Measurable fun k : ℕ => ((min k m : ℕ) : ℝ) := measurable_of_countable _
    exact bounded P (fun i ω => ((min (N i ω) m : ℕ) : ℝ)) (h' m) m (fun i => mf.comp (h.meas i))
      (fun i j ij => (h.indep.indepFun ij).comp mf mf) (fun i => mean_min h i m) fun i ω => by
        rw [Nat.abs_cast]; exact_mod_cast min_le_right _ _
  filter_upwards [cut] with ω hω
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨m, hm⟩ := (tendsto_h'.eventually_ge_atTop (b + 1)).exists
  filter_upwards [(hω m).eventually (lt_mem_nhds (sub_one_lt (h' m)))] with n hn
  have le : average (fun i => min (N i ω) m) n ≤ average (fun i => N i ω) n := by
    unfold average
    gcongr
    exact min_le_left _ _
  linarith

/-! ## Step 3: part (c) -/

/-- The average is `∑_k k f_n(k)`, and so at least the sum of the terms with `1 ≤ k ≤ m`. -/
lemma average_ge (a : ℕ → ℕ) (m n : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * share a n k ≤ average a n := by
  have e : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * share a n k =
      (∑ i ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 m, if a i = k then (k : ℝ) else 0) / n := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [share, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [e, average]
  gcongr with i _
  rw [Finset.sum_ite_eq]
  split <;> simp

/-- For each `m` the averages are finally larger than `∑_{k ≤ m} k p_k - 1`. -/
lemma finally_larger {a : ℕ → ℕ} {p : ℕ → ℝ}
    (h : ∀ k, 1 ≤ k → Tendsto (fun n => share a n k) atTop (𝓝 (p k))) (m : ℕ) :
    ∀ᶠ n in atTop, ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * p k - 1 < average a n := by
  have t : Tendsto (fun n => ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * share a n k) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 m, (k : ℝ) * p k)) :=
    tendsto_finsetSum _ fun k hk => (h k (Finset.mem_Icc.1 hk).1).const_mul _
  filter_upwards [t.eventually (lt_mem_nhds (sub_one_lt _))] with n hn
  exact hn.trans_le (average_ge a m n)

/-- So (b) follows from (a): here `k p_k = 1/(k+1)`, and these numbers have an infinite sum. -/
lemma deduce {a : ℕ → ℕ}
    (h : ∀ k, 1 ≤ k → Tendsto (fun n => share a n k) atTop (𝓝 (1 / ((k : ℝ) * (k + 1))))) :
    Tendsto (average a) atTop atTop := by
  have e (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * (1 / ((k : ℝ) * (k + 1))) = h' (m + 1) - 1 := by
    induction m with
    | zero => simp [h']
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, h', h', Finset.sum_range_succ _ (m + 1)]
      push_cast
      field_simp
      ring
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨m, hm⟩ := ((tendsto_h'.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop (b + 2)).exists
  filter_upwards [finally_larger h m] with n hn
  rw [e] at hn
  simp only [Function.comp_apply] at hm
  linarith

/-! ### The example -/

open scoped Classical in
/-- `a_n = n` if `n` is a power of `4`, and `a_n = 1` otherwise, for `n = i + 1`. -/
def rare (i : ℕ) : ℕ := if ∃ j, i + 1 = 4 ^ j then i + 1 else 1

/-- The limits of the shares: `p_1 = 1`, and all others are `0`. -/
def p (k : ℕ) : ℝ := if k = 1 then 1 else 0

lemma rare_ne {i k : ℕ} (hk : k ≠ 1) (h : rare i = k) : i + 1 = k ∧ ∃ j, i + 1 = 4 ^ j := by
  unfold rare at h
  split at h
  · exact ⟨h, by assumption⟩
  · exact absurd h.symm hk

/-- At most `1 + log₄ n` of the first `n` numbers are not `1`. -/
lemma few (n : ℕ) : ((Finset.range n).filter fun i => ¬ rare i = 1).card ≤ Nat.log 4 n + 1 := by
  have sub : ((Finset.range n).filter fun i => ¬ rare i = 1) ⊆
      (Finset.range (Nat.log 4 n + 1)).image fun j => 4 ^ j - 1 := by
    intro i hi
    obtain ⟨hi, ne⟩ := Finset.mem_filter.1 hi
    have hi := Finset.mem_range.1 hi
    obtain ⟨j, hj⟩ := (rare_ne ne rfl).2
    refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), by omega⟩
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

lemma log_small : Tendsto (fun n : ℕ => ((Nat.log 4 n + 1 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ z
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `(l + 1)² ≤ (2ˡ)² = 4ˡ ≤ n` for `l = log₄ n`
  have sq : (Nat.log 4 n + 1) ^ 2 ≤ n :=
    calc (Nat.log 4 n + 1) ^ 2 ≤ (2 ^ Nat.log 4 n) ^ 2 :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self) 2
      _ = 4 ^ Nat.log 4 n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ n := Nat.pow_log_le_self 4 hn.ne'
  have le : ((Nat.log 4 n + 1 : ℕ) : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by exact_mod_cast sq)
  rw [← Real.sqrt_div_self]
  gcongr

lemma rare_shares (k : ℕ) (_ : 1 ≤ k) : Tendsto (fun n => share rare n k) atTop (𝓝 (p k)) := by
  by_cases h1 : k = 1
  · -- the share of the ones
    have t := log_small.const_sub 1
    rw [sub_zero] at t
    rw [p, ite_eq_left h1, h1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have c := Finset.card_filter_add_card_filter_not (s := Finset.range n) fun i => rare i = 1
      rw [Finset.card_range] at c
      have c' : (n : ℝ) ≤ (((Finset.range n).filter fun i => rare i = 1).card : ℝ) +
          (Nat.log 4 n + 1 : ℕ) := by exact_mod_cast (c.symm.le.trans (add_le_add_right (few n) _))
      rw [share, ← div_self n0.ne', ← sub_div]
      gcongr
      linarith
    · refine Eventually.of_forall fun n => div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  · -- the number `k` occurs at most once
    rw [p, ite_eq_right h1]
    refine squeeze_zero (fun n => by unfold share; positivity) (fun n => ?_)
      tendsto_one_div_atTop_nhds_zero_nat
    unfold share
    gcongr
    have : ((Finset.range n).filter fun i => rare i = k).card ≤ 1 := by
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      have := (rare_ne h1 (Finset.mem_filter.1 hi).2).1
      have := (rare_ne h1 (Finset.mem_filter.1 hj).2).1
      omega
    exact_mod_cast this

/-- At the time `n = 4ʲ` the sum is `n - (j + 1) + (1 + 4 + ⋯ + 4ʲ) = n - (j + 1) + (4 n - 1)/3`. -/
lemma rare_sum (j : ℕ) : ∑ i ∈ Finset.range (4 ^ j), (rare i : ℝ) =
    4 ^ j - (j + 1) + (4 * 4 ^ j - 1) / 3 := by
  classical
  have split (i : ℕ) : (rare i : ℝ) = 1 + if ∃ t, i + 1 = 4 ^ t then (i : ℝ) else 0 := by
    unfold rare
    by_cases h : ∃ t, i + 1 = 4 ^ t
    · rw [ite_eq_left h, ite_eq_left h]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h]; simp
  have places : ((Finset.range (4 ^ j)).filter fun i => ∃ t, i + 1 = 4 ^ t) =
      (Finset.range (j + 1)).image fun t => 4 ^ t - 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, t, ht⟩
      refine ⟨t, Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by norm_num : 1 < 4)).1 ?_), ?_⟩ <;>
        omega
    · rintro ⟨t, ht, rfl⟩
      have h1 : 4 ^ t ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 0 < 4 ^ t := by positivity
      exact ⟨by omega, t, by omega⟩
  have inj : Set.InjOn (fun t : ℕ => 4 ^ t - 1) (Finset.range (j + 1)) := fun s _ t _ e => by
    have h1 : 0 < 4 ^ s := by positivity
    have h2 : 0 < 4 ^ t := by positivity
    have e : 4 ^ s - 1 = 4 ^ t - 1 := e
    exact Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 4)) (by simp only; omega)
  have geo : ∑ t ∈ Finset.range (j + 1), (4 : ℝ) ^ t = (4 * 4 ^ j - 1) / 3 := by
    rw [geom_sum_eq (by norm_num), pow_succ]; ring
  simp_rw [split]
  have terms : ∑ t ∈ Finset.range (j + 1), ((4 ^ t - 1 : ℕ) : ℝ) =
      (4 * 4 ^ j - 1) / 3 - (j + 1) := by
    rw [← geo, Finset.sum_congr rfl (g := fun t => (4 : ℝ) ^ t - 1) fun t _ => ?_,
      Finset.sum_sub_distrib]
    · simp
    · rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, places, Finset.sum_image inj, terms]
  simp
  ring

lemma rare_average :
    Tendsto (fun j : ℕ => average rare (4 ^ j)) atTop (𝓝 (1 + 4 / 3)) := by
  have g {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have z1 : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / 4 ^ j) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => by positivity) (fun j => ?_)
      (g (r := 1 / 2) (by norm_num) (by norm_num))
    have : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast (Nat.lt_two_pow_self (n := j))
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    gcongr
  have z2 := (g (r := 1 / 4) (by norm_num) (by norm_num)).div_const 3
  have := (z1.const_sub 1).add (z2.const_sub (4 / 3))
  simp only [sub_zero, zero_div] at this
  refine this.congr fun j => ?_
  rw [average, rare_sum]
  push_cast
  rw [div_pow, one_pow]
  field_simp

/-- Certifies `x.prob.averages.shares-settle.solution`. (a) Almost surely the share of each `k ≥ 1`
tends to `1 / (k (k + 1))`, for all `k` at once. (b) Almost surely the averages tend to infinity.
(c) For any sequence whose shares tend to numbers `p_k`, the averages are finally larger than
`∑_{k ≤ m} k p_k - 1`, for each `m`; if the limits are those of (a), the averages tend to infinity.
There is a sequence of positive integers with `∑ k p_k = 1` whose averages at the times `4ʲ` tend
to `1 + 4/3 > 2`, so its averages do not tend to `∑ k p_k`. -/
theorem shares_settle :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → Ω → ℕ),
      Waits P N →
      (∀ᵐ ω ∂P, ∀ k, 1 ≤ k →
        Tendsto (fun n => share (fun i => N i ω) n k) atTop (𝓝 (1 / ((k : ℝ) * (k + 1))))) ∧
      ∀ᵐ ω ∂P, Tendsto (average fun i => N i ω) atTop atTop) ∧
    (∀ (a : ℕ → ℕ) (p : ℕ → ℝ),
      (∀ k, 1 ≤ k → Tendsto (fun n => share a n k) atTop (𝓝 (p k))) →
      ∀ m : ℕ, ∀ᶠ n in atTop, ∑ k ∈ Finset.Icc 1 m, (k : ℝ) * p k - 1 < average a n) ∧
    (∀ a : ℕ → ℕ,
      (∀ k, 1 ≤ k → Tendsto (fun n => share a n k) atTop (𝓝 (1 / ((k : ℝ) * (k + 1))))) →
      Tendsto (average a) atTop atTop) ∧
    ∃ (a : ℕ → ℕ) (p : ℕ → ℝ), (∀ i, 1 ≤ a i) ∧
      (∀ k, 1 ≤ k → Tendsto (fun n => share a n k) atTop (𝓝 (p k))) ∧
      HasSum (fun k : ℕ => (k : ℝ) * p k) 1 ∧
      Tendsto (fun j : ℕ => average a (4 ^ j)) atTop (𝓝 (1 + 4 / 3)) ∧
      ¬ Tendsto (average a) atTop (𝓝 1) := by
  refine ⟨fun Ω _ P _ N h => ⟨shares h, averages h⟩, fun a p h m => finally_larger h m,
    fun a h => deduce h, rare, p, fun i => ?_, rare_shares, ?_, rare_average, fun c => ?_⟩
  · unfold rare; split <;> omega
  · convert hasSum_ite_eq (1 : ℕ) (1 : ℝ) using 2 with k
    by_cases h : k = 1 <;> simp [p, h]
  · have := tendsto_nhds_unique rare_average
      (c.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4)))
    norm_num at this

end Arche.Lessons.Next.N12Averages.SharesSettle
