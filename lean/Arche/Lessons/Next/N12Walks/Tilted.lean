import Arche.Lessons.Next.N12Walks.Line
import Arche.Lessons.Next.N12Walks.Visits

/-!
# A walk with an unfair coin

The chance to be ruined without a goal is the limit of the chances with a goal, and the mean number
of visits to the start, counted in two ways, sums a series.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Tilted
open MeasureTheory ProbabilityTheory Set Filter Topology Cut Line
open scoped ENNReal
open Arche.Lessons.FiniteChance.Ruin (Game)

variable {p : ℝ}

/-! ## Step 1: down to zero -/

/-- The walk from `1` with the goal `N`. -/
def game (h0 : 0 < p) (h1 : p < 1) (N : ℕ) (hN : 0 < N) : Game := ⟨N, p, hN, h0, h1⟩

/-- A walk from `x` that is at `0` after at most `t` steps has not been at a height above `x + t`
before. -/
lemma goal_far (h0 : 0 ≤ p) (h1 : p ≤ 1) (N : ℤ) (t : ℕ) (x : ℤ) (h : x + t < N) (hN : 0 < N) :
    g p 0 ∅ t x = g p 0 {N} t x := by
  have ne : (0 : ℤ) ∉ ({N} : Set ℤ) := by simp only [mem_singleton_iff]; omega
  induction t generalizing x with
  | zero =>
    by_cases e : x = 0
    · rw [e, g_here h0 h1 (notMem_empty _), g_here h0 h1 ne]
    · rw [g_zero _ _ e, g_zero _ _ e]
  | succ t ih =>
    push_cast at h
    by_cases e : x = 0
    · rw [e, g_here h0 h1 (notMem_empty _), g_here h0 h1 ne]
    · rw [g_succ h0 h1 e (notMem_empty _), g_succ h0 h1 e (by simp only [mem_singleton_iff]; omega),
        ih _ (by omega), ih _ (by omega)]

/-- The chance `h_N` to reach `N` before `0` from the height `1`. -/
def h (p : ℝ) (N : ℕ) : ℝ :=
  if p = 1 / 2 then 1 / N else (1 - (1 - p) / p) / (1 - ((1 - p) / p) ^ N)

lemma lose (h0 : 0 < p) (h1 : p < 1) (N : ℕ) (hN : 0 < N) : G p 0 {(N : ℤ)} 1 = 1 - h p N := by
  let R := game h0 h1 N hN
  have k := G_lose R 1 hN
  have b := (R.byEquations 1 hN).2.2.2
  change G p 0 {(N : ℤ)} ((1 : ℕ) : ℤ) = _ at k
  rw [Nat.cast_one] at k
  rw [k, h]
  split_ifs with e
  · rw [(b.1 e).1, Nat.cast_one]; rfl
  · rw [(b.2 e).1, pow_one]; rfl

/-- The limit of `h_N` is `0` for `q ≥ p` and `1 - q/p` for `q < p`. -/
lemma h_limit (h0 : 0 < p) (h1 : p < 1) :
    Tendsto (h p) atTop (𝓝 (1 - min 1 ((1 - p) / p))) := by
  unfold h
  set r := (1 - p) / p with hr
  have r0 : 0 < r := div_pos (by linarith) h0
  split_ifs with e
  · have : r = 1 := by rw [hr, e]; norm_num
    simpa [this] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  rcases lt_or_gt_of_ne (show r ≠ 1 by rw [hr, Ne, div_eq_one_iff_eq h0.ne']; contrapose e; linarith)
    with lt | gt
  · rw [min_eq_right lt.le]
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le lt).const_sub 1
    have := (tendsto_const_nhds (x := 1 - r)).div this (by norm_num)
    rwa [sub_zero, div_one] at this
  · rw [min_eq_left gt.le, sub_self]
    have := tendsto_atTop_add_const_left atTop (-1) (tendsto_pow_atTop_atTop_of_one_lt gt)
    have := this.const_div_atTop (r - 1)
    refine this.congr fun N => ?_
    rw [← neg_div_neg_eq]; ring_nf

/-- A walk from `1` ever reaches `0` with the chance `min (1, q/p)`. -/
theorem down (h0 : 0 < p) (h1 : p < 1) : G p 0 ∅ 1 = min 1 ((1 - p) / p) := by
  have lim : Tendsto (fun t : ℕ => 1 - h p (t + 2)) atTop (𝓝 (min 1 ((1 - p) / p))) := by
    have := ((tendsto_add_atTop_iff_nat 2).2 (h_limit h0 h1)).const_sub 1
    rwa [sub_sub_cancel] at this
  refine le_antisymm (le_of_tendsto_of_tendsto' (g_limit h0.le h1.le 0 ∅ 1) lim fun t => ?_)
    (le_of_tendsto' lim fun t => ?_)
  · rw [goal_far h0.le h1.le ((t + 2 : ℕ) : ℤ) t 1 (by push_cast; omega) (by push_cast; omega),
      ← lose h0 h1 (t + 2) (by omega)]
    exact g_le_G h0.le h1.le _ _ _ _
  · rw [← lose h0 h1 (t + 2) (by omega)]
    exact G_mono h0.le h1.le 0 (empty_subset _) 1

/-! ## Step 2: home again -/

section walk
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {s : ℕ → Ω → ℤ}

/-- Part (a) for any walk. -/
theorem from_one (H : Steps μ s p) (h0 : 0 < p) (h1 : p < 1) :
    μ.real {ω | ∃ n, 1 + ∑ i ∈ Finset.range n, s i ω = 0} = min 1 ((1 - p) / p) := by
  rw [← down h0 h1, G, measureReal_def, measureReal_def, ← H.chance (measurable_reach _ _ _)]
  congr 2
  ext ω; simp [Reach, S]

/-- From `-1` the walk reaches `0` with the chance `min (1, p/q)`: the two directions are
exchanged. -/
lemma up_home (h0 : 0 < p) (h1 : p < 1) : G p 0 ∅ (-1) = min 1 (p / (1 - p)) := by
  have := coin_prob h0.le h1.le
  have k := from_one (canonical h0.le h1.le).neg (sub_pos.2 h1) (by linarith)
  rw [sub_sub_cancel] at k
  rw [← k, G]
  congr 1
  ext w
  simp only [Reach, S, mem_ofPred_eq, mem_empty_iff_false, not_false_eq_true, implies_true, and_true,
    Finset.sum_neg_distrib]
  exact exists_congr fun n => by omega

/-- The event that the walk returns to its start. -/
def Back : Set (ℕ → ℤ) := {w | ∃ n, 1 ≤ n ∧ S w n = 0}

lemma measurable_back : MeasurableSet Back := by
  have : Back = ⋃ n, ⋃ _ : 1 ≤ n, {w | 0 + S w n ∈ ({0} : Set ℤ)} := by
    ext w; simp [Back]
  rw [this]
  exact .iUnion fun n => .iUnion fun _ => measurable_at 0 {0} n

lemma back (h0 : 0 < p) (h1 : p < 1) : (seq (coin p)).real Back = 1 - |p - (1 - p)| := by
  have key (z : ℤ) (w : ℕ → ℤ) (hw : w 0 = z) : w ∈ Back ↔ later 1 w ∈ Reach 0 ∅ z := by
    simp only [Back, Reach, mem_ofPred_eq, mem_empty_iff_false, not_false_eq_true, implies_true,
      and_true]
    constructor
    · rintro ⟨n, hn, e⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨n, by rw [← hw, ← S_succ, e]⟩
    · rintro ⟨n, e⟩
      exact ⟨n + 1, by omega, by rw [S_succ, hw, e]⟩
  rw [first_step h0.le h1.le measurable_back (measurable_reach _ _ _) (measurable_reach _ _ _)
    (key 1) (key (-1))]
  change p * G p 0 ∅ 1 + (1 - p) * G p 0 ∅ (-1) = _
  have q0 : 0 < 1 - p := sub_pos.2 h1
  rw [down h0 h1, up_home h0 h1]
  rcases le_total p (1 - p) with le | le
  · rw [min_eq_left ((one_le_div h0).2 le), min_eq_right ((div_le_one q0).2 le),
      abs_of_nonpos (by linarith)]
    field_simp; ring
  · rw [min_eq_right ((div_le_one h0).2 le), min_eq_left ((one_le_div q0).2 le),
      abs_of_nonneg (by linarith)]
    field_simp; ring

/-- The chance of a return, for any walk. -/
theorem returns (H : Steps μ s p) (h0 : 0 < p) (h1 : p < 1) :
    μ.real {ω | ∃ n, 1 ≤ n ∧ ∑ i ∈ Finset.range n, s i ω = 0} = 1 - |p - (1 - p)| := by
  rw [← back h0 h1, measureReal_def, measureReal_def, ← H.chance measurable_back]
  rfl

/-- The walk on the line is a walk on the group of the integers. -/
lemma on_group (H : Steps μ s p) :
    Visits.Steps μ (fun i ω => Multiplicative.ofAdd (s i ω)) where
  meas i := (measurable_of_countable Multiplicative.ofAdd).comp (H.meas i)
  indep := H.indep.comp (fun _ => Multiplicative.ofAdd) fun _ => measurable_of_countable _
  law i := (IdentDistrib.mk (H.meas i).aemeasurable (H.meas 0).aemeasurable
    (by rw [H.step_law, H.step_law])).comp (measurable_of_countable Multiplicative.ofAdd)

lemma pos_eq (w : ℕ → ℤ) (n : ℕ) :
    Visits.pos (fun i => Multiplicative.ofAdd (w i)) n = 1 ↔ S w n = 0 := by
  have : Visits.pos (fun i => Multiplicative.ofAdd (w i)) n = Multiplicative.ofAdd (S w n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Visits.pos, ih, S, S, Finset.sum_range_succ, ofAdd_add]
  rw [this, ofAdd_eq_one]

/-- The mean number of visits, by `prob.walks.visits`: the sum over the times, and `1 / |p - q|`. -/
theorem mean_visits (H : Steps μ s p) (h0 : 0 < p) (h1 : p < 1) (ne : p ≠ 1 - p) :
    ∫⁻ ω, ({n | ∑ i ∈ Finset.range n, s i ω = 0}.encard : ℝ≥0∞) ∂μ =
        ENNReal.ofReal (1 / |p - (1 - p)|) ∧
      ∑' n, μ {ω | ∑ i ∈ Finset.range n, s i ω = 0} = ENNReal.ofReal (1 / |p - (1 - p)|) := by
  obtain ⟨-, -, times, series, geom⟩ := Visits.visits (on_group H)
  have pos : 0 < |p - (1 - p)| := abs_pos.2 (sub_ne_zero.2 ne)
  have F : Visits.F μ (fun i ω => Multiplicative.ofAdd (s i ω)) =
      ENNReal.ofReal (1 - |p - (1 - p)|) := by
    rw [← returns H h0 h1, ofReal_measureReal]
    simp only [Visits.F, Visits.IsReturn, pos_eq]
    rfl
  have value : (1 - Visits.F μ (fun i ω => Multiplicative.ofAdd (s i ω)))⁻¹ =
      ENNReal.ofReal (1 / |p - (1 - p)|) := by
    have le : |p - (1 - p)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [F, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel,
      ← ENNReal.ofReal_inv_of_pos pos, one_div]
  rw [series, geom, value] at times
  rw [geom, value] at series
  refine ⟨?_, ?_⟩
  · rw [← times]; simp only [Visits.V, pos_eq]; rfl
  · rw [← series]; simp only [Visits.u, pos_eq]; rfl

end walk

/-! ## Step 3: the series -/

lemma measurable_sum_eq (n : ℕ) (z : ℤ) : MeasurableSet {w : ℕ → ℤ | S w n = z} :=
  (measurable_S n) (measurableSet_singleton z)

/-- The place after `n + 1` steps, by the first step. -/
lemma place_succ (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (z : ℤ) :
    (seq (coin p)).real {w | S w (n + 1) = z} = p * (seq (coin p)).real {w | S w n = z - 1} +
      (1 - p) * (seq (coin p)).real {w | S w n = z + 1} :=
  first_step h0 h1 (measurable_sum_eq _ _) (measurable_sum_eq _ _) (measurable_sum_eq _ _)
    (fun w e => by simp only [mem_ofPred_eq, S_succ, e]; omega)
    (fun w e => by simp only [mem_ofPred_eq, S_succ, e]; omega)

/-- The place after `n` steps is at least `-n`, and it is even or odd with `n`. -/
lemma place_none (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (z : ℤ) (h : z < -n ∨ (n + z) % 2 = 1) :
    (seq (coin p)).real {w | S w n = z} = 0 := by
  induction n generalizing z with
  | zero =>
    have : {w : ℕ → ℤ | S w 0 = z} = ∅ :=
      eq_empty_of_forall_notMem fun w (e : 0 = z) => by simp at h; omega
    rw [this, measureReal_empty]
  | succ n ih =>
    push_cast at h
    rw [place_succ h0 h1, ih _ (by omega), ih _ (by omega)]; ring

/-- Exactly `k` of the first `n` steps go up with the chance `C(n,k) p^k q^(n-k)`. -/
lemma place (h0 : 0 ≤ p) (h1 : p ≤ 1) (n k : ℕ) :
    (seq (coin p)).real {w | S w n = 2 * k - n} = n.choose k * p ^ k * (1 - p) ^ (n - k) := by
  have := coin_prob h0 h1
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [S]
    · have : {w : ℕ → ℤ | S w 0 = 2 * ((k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)} = ∅ :=
        eq_empty_of_forall_notMem fun w (e : 0 = _) => by push_cast at e; omega
      rw [this]; simp
  | succ n ih =>
    rw [place_succ h0 h1]
    have d : (2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ)) + 1 = 2 * k - n := by push_cast; ring
    rw [d, ih]
    rcases k with _ | k
    · rw [place_none h0 h1 _ _ (by push_cast; omega)]
      simp only [Nat.choose_zero_right, Nat.sub_zero, pow_succ]; ring
    · have u : (2 * ((k + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) - 1 = 2 * k - n := by push_cast; ring
      rw [u, ih, Nat.choose_succ_succ, Nat.add_sub_add_right]
      rcases lt_or_ge n (k + 1) with lt | ge
      · rw [Nat.choose_eq_zero_of_lt lt]; push_cast; ring
      · rw [show n - k = n - (k + 1) + 1 by omega]; push_cast; ring

/-- Part (c). -/
theorem series {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1 / 4) :
    HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) * x ^ n) (1 / √(1 - 4 * x)) := by
  rcases hx.eq_or_lt with rfl | pos
  · convert hasSum_single (f := fun n : ℕ => ((2 * n).choose n : ℝ) * 0 ^ n) 0
      fun n hn => by simp [hn] using 1
    simp
  set d := √(1 - 4 * x) with hd
  have dd : d ^ 2 = 1 - 4 * x := Real.sq_sqrt (by linarith)
  have d0 : 0 < d := Real.sqrt_pos.2 (by linarith)
  have d1 : d < 1 := by nlinarith
  let p := (1 + d) / 2
  have h0 : 0 < p := by simp only [p]; linarith
  have h1 : p < 1 := by simp only [p]; linarith
  have pq : p * (1 - p) = x := by simp only [p]; linear_combination -dd / 4
  have diff : p - (1 - p) = d := by simp only [p]; ring
  have := coin_prob h0.le h1.le
  have m := (mean_visits (canonical h0.le h1.le) h0 h1 (sub_ne_zero.1 (diff ▸ d0.ne'))).2
  rw [diff, abs_of_pos d0] at m
  -- after an odd number of steps the walk is not at `0`
  have even (n : ℕ) : (seq (coin p)) {w | S w (2 * n) = 0} =
      ENNReal.ofReal (((2 * n).choose n : ℝ) * x ^ n) := by
    have k := place h0.le h1.le (2 * n) n
    rw [show (2 * (n : ℤ) - ((2 * n : ℕ) : ℤ)) = 0 by push_cast; ring,
      show 2 * n - n = n by omega, mul_assoc, ← mul_pow, pq] at k
    rw [← k, ofReal_measureReal]
  have sum : ∑' n : ℕ, ENNReal.ofReal (((2 * n).choose n : ℝ) * x ^ n) =
      ENNReal.ofReal (1 / d) := by
    rw [← m]
    simp_rw [← even]
    refine (mul_right_injective₀ (two_ne_zero (α := ℕ))).tsum_eq
      (f := fun n => (seq (coin p)) {w | S w n = 0}) fun n hn => ?_
    by_contra odd
    have : (n : ℤ) % 2 = 1 := by
      by_contra c
      exact odd ⟨n / 2, by simp only; omega⟩
    exact hn ((measureReal_eq_zero_iff).1 (place_none h0.le h1.le n 0 (by omega)))
  have nn (n : ℕ) : 0 ≤ ((2 * n).choose n : ℝ) * x ^ n := by positivity
  have sm : Summable fun n : ℕ => ((2 * n).choose n : ℝ) * x ^ n := by
    have := ENNReal.summable_toReal (sum ▸ ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (nn _)] using this
  rw [← ENNReal.ofReal_tsum_of_nonneg nn sm,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg nn) (by positivity)] at sum
  exact sum ▸ sm.hasSum

/-- `prob.walks.tilted.proof`. The steps `s 0, s 1, …` are independent, each `1` with the chance `p`
and `-1` with the chance `q = 1 - p`, on any probability space. (a) The walk from `1` ever reaches
`0`. (b) The walk from `0` returns, and its mean number of visits to `0`, the start included.
(c) The series. -/
theorem tilted :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → Ω → ℤ)
      (p q : ℝ), 0 < p → p < 1 → q = 1 - p → Steps μ s p →
      μ.real {ω | ∃ n, 1 + ∑ i ∈ Finset.range n, s i ω = 0} = min 1 (q / p) ∧
      (μ.real {ω | ∃ n, 1 ≤ n ∧ ∑ i ∈ Finset.range n, s i ω = 0} = 1 - |p - q| ∧
        1 - |p - q| = 2 * min p q ∧
        (p ≠ q → ∫⁻ ω, ({n | ∑ i ∈ Finset.range n, s i ω = 0}.encard : ℝ≥0∞) ∂μ =
          ENNReal.ofReal (1 / |p - q|)))) ∧
    ∀ x : ℝ, 0 ≤ x → x < 1 / 4 →
      HasSum (fun n : ℕ => ((2 * n).choose n : ℝ) * x ^ n) (1 / √(1 - 4 * x)) := by
  refine ⟨?_, fun x => series⟩
  rintro Ω _ μ _ s p q h0 h1 rfl H
  refine ⟨from_one H h0 h1, returns H h0 h1, ?_, fun ne => (mean_visits H h0 h1 ne).1⟩
  rcases le_total p (1 - p) with le | le
  · rw [min_eq_left le, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right le, abs_of_nonneg (by linarith)]; ring

end Arche.Lessons.Next.N12Walks.Tilted
