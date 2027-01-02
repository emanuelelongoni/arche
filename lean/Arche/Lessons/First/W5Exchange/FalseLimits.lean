import Arche.Lessons.CompactSpaces.Dini

/-!
# Three false claims about limits of functions and of tables

For each claim there is a proposition that states it and a proof of its negation with the
witness of the text: the powers `xⁿ`, the tent that moves to the edge, and `m / (m + n)`.
-/

open Set Filter Topology

namespace Arche.Lessons.First.W5Exchange.FalseLimits

/-! ## A pointwise limit of continuous functions -/

/-- ana.exchange.false-pointwise, the claim that is refuted. -/
def PointwiseClaim : Prop :=
  ∀ (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (g : Icc (0 : ℝ) 1 → ℝ), (∀ n, 1 ≤ n → Continuous (f n)) →
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → Continuous g

/-- The limit of the powers on `[0,1]`: `0` below `1`, and `1` at `1`. -/
noncomputable def powerLimit (x : Icc (0 : ℝ) 1) : ℝ := if (x : ℝ) < 1 then 0 else 1

theorem power_tendsto (x : Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (x : ℝ) ^ n) atTop (𝓝 (powerLimit x)) := by
  by_cases h : (x : ℝ) < 1
  · rw [powerLimit, ite_eq_left h]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1 h
  · rw [powerLimit, ite_eq_right h, le_antisymm x.2.2 (not_lt.mp h)]
    simp

/-- The points `1 - 1/(n+1)` of `[0,1]`, which tend to `1` from below. -/
noncomputable def below (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨1 - 1 / ((n : ℝ) + 1), by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)
    have h' : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith⟩

theorem below_lt (n : ℕ) : (below n : ℝ) < 1 := by
  have h' : 0 < 1 / ((n : ℝ) + 1) := by positivity
  change 1 - 1 / ((n : ℝ) + 1) < 1
  linarith

theorem below_tendsto : Tendsto below atTop (𝓝 ⟨1, zero_le_one, le_rfl⟩) := by
  refine tendsto_subtype_rng.mpr ?_
  simpa [below] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

/-- The limit is not continuous at `1`. -/
theorem powerLimit_jumps : ¬ ContinuousAt powerLimit ⟨1, zero_le_one, le_rfl⟩ := by
  intro h
  have h2 := h.tendsto.comp below_tendsto
  have e : powerLimit ∘ below = fun _ => 0 := funext fun n => ite_eq_left (below_lt n)
  rw [e, show powerLimit ⟨1, zero_le_one, le_rfl⟩ = 1 from ite_eq_right (lt_irrefl _)] at h2
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h2)

/-- ana.exchange.false-pointwise.witness. The powers `xⁿ` refute the claim. -/
theorem pointwise_limit_not_continuous :
    (∀ n : ℕ, Continuous fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n) ∧
    (∀ x : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => (x : ℝ) ^ n) atTop (𝓝 (powerLimit x))) ∧
    ¬ ContinuousAt powerLimit ⟨1, zero_le_one, le_rfl⟩ ∧
    ¬ PointwiseClaim :=
  have c (n : ℕ) : Continuous fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n := by fun_prop
  ⟨c, power_tendsto, powerLimit_jumps, fun claim =>
    powerLimit_jumps (claim _ _ (fun n _ => c n) power_tendsto).continuousAt⟩

/-- Two limits in two orders. For `x → 1` from below and then `n → ∞` the result is `1`; for
`n → ∞` and then `x → 1` from below it is `0`. -/
theorem two_orders :
    (∀ n : ℕ, Tendsto (fun x : ℝ => x ^ n) (𝓝[<] 1) (𝓝 1)) ∧
    Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) ∧
    (∀ x ∈ Ico (0 : ℝ) 1, Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)) ∧
    Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨fun n => ?_, tendsto_const_nhds,
    fun x hx => tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2, tendsto_const_nhds⟩
  have h : ContinuousAt (fun x : ℝ => x ^ n) 1 := by fun_prop
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

/-- Where the argument breaks. (1) Near `1` a small value of `xⁿ` needs a large `n`: every `N` has
an `x < 1` with `xⁿ ≥ 1/2` for all `n ≤ N`. (2) At `1` the function `xⁿ` has the slope `n`.
(3) For every `n` the points closer to `1` than some `δ` do have `xⁿ` near `1`. (4) But the two
steps are never short together: `xⁿ` and `1 - xⁿ` are not both less than `1/2`. -/
theorem pointwise_break :
    (∀ N : ℕ, ∃ x ∈ Ico (0 : ℝ) 1, ∀ n ≤ N, 1 / 2 ≤ x ^ n) ∧
    (∀ n : ℕ, deriv (fun x : ℝ => x ^ n) 1 = n) ∧
    (∀ n : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ico (0 : ℝ) 1, 1 - x < δ → |x ^ n - 1| < ε) ∧
    (∀ x : ℝ, ∀ n : ℕ, ¬ (|x ^ n - 0| < 1 / 2 ∧ |x ^ n - 1| < 1 / 2)) := by
  have near (n : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∃ δ > 0, ∀ x ∈ Ico (0 : ℝ) 1, 1 - x < δ → |x ^ n - 1| < ε := by
    have h : ContinuousAt (fun x : ℝ => x ^ n) 1 := by fun_prop
    obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp h ε he
    refine ⟨δ, hd, fun x hx hxd => ?_⟩
    have := h (x := x) (by rwa [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.2])])
    simpa [Real.dist_eq] using this
  refine ⟨fun N => ?_, fun n => by simp, near, fun x n h => ?_⟩
  · obtain ⟨δ, hd, h⟩ := near N (1 / 2) (by norm_num)
    have hx : max 0 (1 - δ / 2) ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
    refine ⟨_, hx, fun n hn => ?_⟩
    have h1 := (abs_lt.mp (h _ hx (by linarith [le_max_right 0 (1 - δ / 2)]))).1
    have h2 := pow_le_pow_of_le_one hx.1 hx.2.le hn
    linarith
  · have h1 := (abs_lt.mp h.1).2
    have h2 := (abs_lt.mp h.2).1
    linarith

/-! ## A continuous limit -/

/-- ana.exchange.false-continuous-limit, the claim that is refuted. -/
def ContinuousLimitClaim : Prop :=
  ∀ (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (g : Icc (0 : ℝ) 1 → ℝ), (∀ n, 1 ≤ n → Continuous (f n)) →
    Continuous g → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → TendstoUniformly f g atTop

/-- The tent: `nx` up to `1/n`, then `2 - nx` up to `2/n`, then `0`. -/
noncomputable def tent (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / n then n * x else if x ≤ 2 / n then 2 - n * x else 0

theorem tent_left {n : ℕ} {x : ℝ} (h : x ≤ 1 / n) : tent n x = n * x := ite_eq_left h

theorem tent_middle {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : 1 / n ≤ x) (h' : x ≤ 2 / n) :
    tent n x = 2 - n * x := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  rcases h.eq_or_lt with rfl | h
  · rw [tent_left le_rfl, mul_one_div_cancel p.ne']; norm_num
  · rw [tent, ite_eq_right h.not_ge, ite_eq_left h']

theorem tent_right {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : 2 / n ≤ x) : tent n x = 0 := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) / n < 2 / n := by gcongr; norm_num
  rcases h.eq_or_lt with rfl | h
  · rw [tent_middle hn h1.le le_rfl, mul_div_cancel₀ _ p.ne', sub_self]
  · rw [tent, ite_eq_right (h1.trans h).not_ge, ite_eq_right h.not_ge]

theorem tent_continuous {n : ℕ} (hn : 1 ≤ n) : Continuous (tent n) := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) / n < 2 / n := by gcongr; norm_num
  refine Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · rintro x rfl
    rw [mul_div_cancel₀ _ p.ne', sub_self]
  · rintro x rfl
    rw [ite_eq_left h1.le, mul_one_div_cancel p.ne']
    norm_num

/-- The values lie between `0` and `1` on `x ≥ 0`. -/
theorem tent_mem {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tent n x ∧ tent n x ≤ 1 := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_total x (1 / n) with h | h
  · rw [tent_left h]
    exact ⟨by positivity, by rwa [mul_comm, ← le_div_iff₀ p]⟩
  · rcases le_total x (2 / n) with h' | h'
    · rw [tent_middle hn h h']
      have h1 := (div_le_iff₀ p).mp h
      have h2 := (le_div_iff₀ p).mp h'
      constructor <;> linarith
    · rw [tent_right hn h']
      exact ⟨le_rfl, zero_le_one⟩

/-- The limit: `f_n(0) = 0`, and for `x > 0` all `n ≥ 2/x` give `f_n(x) = 0`. -/
theorem tent_zero (n : ℕ) : tent n 0 = 0 := by
  rw [tent_left (by positivity), mul_zero]

theorem tent_eventually {x : ℝ} (hx : 0 < x) {n : ℕ} (h : 2 / x ≤ n) : tent n x = 0 := by
  have p : (0 : ℝ) < n := (by positivity : 0 < 2 / x).trans_le h
  exact tent_right (by exact_mod_cast p) ((div_le_comm₀ hx p).mp h)

theorem scaled_tendsto (c : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => c n * tent n x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  rcases hx.eq_or_lt with rfl | hx
  · exact Eventually.of_forall fun n => by simp only [tent_zero, mul_zero]
  · filter_upwards [eventually_ge_atTop ⌈2 / x⌉₊] with n hn
    rw [tent_eventually hx (Nat.ceil_le.mp hn), mul_zero]

theorem tent_tendsto {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => tent n x) atTop (𝓝 0) := by
  simpa using scaled_tendsto (fun _ => 1) hx

/-- The top of the tent. -/
theorem tent_top {n : ℕ} (hn : 1 ≤ n) : tent n (1 / n) = 1 := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tent_left le_rfl, mul_one_div_cancel p.ne']

theorem top_mem {n : ℕ} (hn : 1 ≤ n) : 1 / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩

/-- The largest error is `1` for every `n`. -/
theorem largest_error {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (range fun x : Icc (0 : ℝ) 1 => |tent n x - 0|) 1 := by
  constructor
  · exact ⟨⟨_, top_mem hn⟩, by simp only [tent_top hn]; norm_num⟩
  · rintro _ ⟨x, rfl⟩
    have h := tent_mem hn x.2.1
    simpa only [sub_zero, abs_of_nonneg h.1] using h.2

/-- ana.exchange.false-continuous-limit.witness. The tents refute the claim. -/
theorem continuous_limit_not_uniform :
    (∀ n : ℕ, 1 ≤ n → Continuous fun x : Icc (0 : ℝ) 1 => tent n x) ∧
    (∀ x : Icc (0 : ℝ) 1, Tendsto (fun n => tent n x) atTop (𝓝 0)) ∧
    (∀ n : ℕ, 1 ≤ n → IsGreatest (range fun x : Icc (0 : ℝ) 1 => |tent n x - 0|) 1) ∧
    ¬ TendstoUniformly (fun n (x : Icc (0 : ℝ) 1) => tent n x) (fun _ => 0) atTop ∧
    ¬ ContinuousLimitClaim := by
  have c (n : ℕ) (hn : 1 ≤ n) : Continuous fun x : Icc (0 : ℝ) 1 => tent n x :=
    (tent_continuous hn).comp continuous_subtypeVal
  have no : ¬ TendstoUniformly (fun n (x : Icc (0 : ℝ) 1) => tent n x) (fun _ => 0) atTop := by
    intro h
    obtain ⟨n, h, hn⟩ :=
      ((Metric.tendstoUniformly_iff.mp h 1 one_pos).and (eventually_ge_atTop 1)).exists
    have h1 := h ⟨_, top_mem hn⟩
    simp only [tent_top hn] at h1
    norm_num at h1
  exact ⟨c, fun x => tent_tendsto x.2.1, fun n => largest_error, no,
    fun claim => no (claim _ _ c continuous_const fun x => tent_tendsto x.2.1)⟩

/-- For `n ≥ 2` the tent has the area `1/n`. -/
theorem tent_area {n : ℕ} (hn : 2 ≤ n) : ∫ x in (0 : ℝ)..1, tent n x = 1 / n := by
  have hn1 : 1 ≤ n := by omega
  have p : (0 : ℝ) < n := by exact_mod_cast hn1
  have h0 : (0 : ℝ) ≤ 1 / n := by positivity
  have h1 : (1 : ℝ) / n ≤ 2 / n := by gcongr; norm_num
  have h2 : (2 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) p.le
  have int (a b : ℝ) : IntervalIntegrable (tent n) MeasureTheory.volume a b :=
    (tent_continuous hn1).intervalIntegrable a b
  have i1 : ∫ x in (0 : ℝ)..1 / n, tent n x = 1 / (2 * n) := by
    rw [intervalIntegral.integral_congr (g := fun x => (n : ℝ) * x) fun x hx => ?_]
    · rw [intervalIntegral.integral_const_mul, integral_id]
      field_simp
      ring
    · rw [uIcc_of_le h0] at hx
      exact tent_left hx.2
  have i2 : ∫ x in (1 / n : ℝ)..2 / n, tent n x = 1 / (2 * n) := by
    rw [intervalIntegral.integral_congr (g := fun x => 2 - (n : ℝ) * x) fun x hx => ?_]
    · rw [intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (u := fun x : ℝ => (n : ℝ) * x) (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
        smul_eq_mul]
      field_simp
      ring
    · rw [uIcc_of_le h1] at hx
      exact tent_middle hn1 hx.1 hx.2
  have i3 : ∫ x in (2 / n : ℝ)..1, tent n x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le h2] at hx
      exact tent_right hn1 hx.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 (1 / n)) (int _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (int (1 / n) (2 / n)) (int _ 1), i1, i2, i3]
  field_simp
  ring

/-- Areas. The functions `n f_n` tend to `0` at each point, but the area under each is `1` for
`n ≥ 2`. So the areas do not tend to the area `0` under the limit. -/
theorem areas :
    (∀ n : ℕ, 2 ≤ n → ∫ x in (0 : ℝ)..1, tent n x = 1 / n) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => n * tent n x) atTop (𝓝 0)) ∧
    (∀ n : ℕ, 2 ≤ n → ∫ x in (0 : ℝ)..1, n * tent n x = 1) ∧
    ¬ Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, n * tent n x) atTop
      (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
  have one (n : ℕ) (hn : 2 ≤ n) : ∫ x in (0 : ℝ)..1, n * tent n x = 1 := by
    have p : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [intervalIntegral.integral_const_mul, tent_area hn, mul_one_div_cancel p.ne']
  refine ⟨fun n => tent_area, fun x hx => scaled_tendsto (fun n => n) hx.1, one, fun h => ?_⟩
  have h' := h.congr' ((eventually_ge_atTop 2).mono one)
  rw [intervalIntegral.integral_zero] at h'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

/-- What is true. The claim holds if in addition the values at each point decrease; this follows
from Dini's theorem (`top.compact.dini`) for `-f_1 ≤ -f_2 ≤ ⋯`. -/
theorem decreasing_uniform (f : ℕ → Icc (0 : ℝ) 1 → ℝ) (g : Icc (0 : ℝ) 1 → ℝ)
    (hf : ∀ n, 1 ≤ n → Continuous (f n)) (hg : Continuous g)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (dec : ∀ n, 1 ≤ n → ∀ x, f (n + 1) x ≤ f n x) : TendstoUniformly f g atTop := by
  have mono : Monotone fun n x => -f (n + 1) x :=
    monotone_nat_of_le_succ fun n x => neg_le_neg (dec (n + 1) (by omega) x)
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := CompactSpaces.Dini.uniformError (fun n x => -f (n + 1) x) (fun x => -g x)
    (fun n => (hf (n + 1) (by omega)).neg) mono
    (fun x => ((tendsto_add_atTop_iff_nat 1).mpr (lim x)).neg) hg.neg ε he
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn x
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have above : g x ≤ f (k + 1) x :=
    le_of_tendsto (lim x) ((eventually_ge_atTop (k + 1)).mono fun m hm =>
      Nat.le_induction le_rfl (fun j hj ih => (dec j (by omega) x).trans ih) m hm)
  have h := hN k (by omega) x
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- The tents do not decrease: at `1/n` the value `1` of `f_n` is larger than `f_m(1/n) = m/n`. -/
theorem tent_not_decreasing {m n : ℕ} (hm : 1 ≤ m) (h : m < n) :
    tent m (1 / n) = m / n ∧ tent m (1 / n) < tent n (1 / n) := by
  have pm : (0 : ℝ) < m := by exact_mod_cast hm
  have hr : (m : ℝ) < n := by exact_mod_cast h
  have e : tent m (1 / n) = m / n := by
    rw [tent_left (one_div_le_one_div_of_le pm hr.le), mul_one_div]
  refine ⟨e, ?_⟩
  rw [e, tent_top (by omega), div_lt_one (pm.trans hr)]
  exact hr

/-! ## The two iterated limits -/

/-- ana.exchange.false-iterated, the claim that is refuted. -/
def IteratedClaim : Prop :=
  ∀ (a : ℕ → ℕ → ℝ) (b c : ℕ → ℝ) (B C : ℝ),
    (∀ m, 1 ≤ m → Tendsto (fun n => a m n) atTop (𝓝 (b m))) →
    (∀ n, 1 ≤ n → Tendsto (fun m => a m n) atTop (𝓝 (c n))) →
    Tendsto b atTop (𝓝 B) → Tendsto c atTop (𝓝 C) → B = C

/-- The share of `m` in `m + n`. -/
noncomputable def share (m n : ℕ) : ℝ := m / (m + n)

theorem share_row (m : ℕ) : Tendsto (fun n => share m n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- `m/(m+n) = 1 - n/(m+n)` for `m ≥ 1`. -/
theorem share_column (n : ℕ) : Tendsto (fun m => share m n) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => 1 - (n : ℝ) / (m + n)) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ((eventually_ge_atTop 1).mono fun m hm => ?_)
  have p : (0 : ℝ) < m := by exact_mod_cast hm
  have : (m : ℝ) + n ≠ 0 := by positivity
  change 1 - (n : ℝ) / (m + n) = m / (m + n)
  field_simp
  ring

/-- ana.exchange.false-iterated.witness. One order gives `0`, the other gives `1`. -/
theorem iterated_limits_differ :
    (∀ m, 1 ≤ m → Tendsto (fun n => share m n) atTop (𝓝 0)) ∧
    (∀ n, 1 ≤ n → Tendsto (fun m => share m n) atTop (𝓝 1)) ∧
    ¬ IteratedClaim :=
  ⟨fun m _ => share_row m, fun n _ => share_column n, fun claim => zero_ne_one
    (claim share (fun _ => 0) (fun _ => 1) 0 1 (fun m _ => share_row m) (fun n _ => share_column n)
      tendsto_const_nhds tendsto_const_nhds)⟩

/-- Where the argument breaks. For large `m` and `n` the entry `m/(m+n)` still takes every
rational value `q` strictly between `0` and `1`, at `n : m = (1 - q) : q`, and so it comes as near
as one likes to every real number in `[0,1]`. -/
theorem share_any_rational {q : ℚ} (h0 : 0 < q) (h1 : q < 1) (N : ℕ) :
    ∃ m ≥ N, ∃ n ≥ N, share m n = q := by
  have hnum : 0 < q.num := Rat.num_pos.mpr h0
  have hlt : q.num < q.den := by
    have := Rat.lt_iff q 1 |>.mp h1
    simpa using this
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have ha0 : 0 < a := by omega
  have hab : a < q.den := by omega
  obtain ⟨b, hb⟩ : ∃ b, q.den = a + b := ⟨q.den - a, by omega⟩
  have hb0 : 0 < b := by omega
  have hq : (q : ℝ) = a / (a + b) := by
    rw [Rat.cast_def, ha, hb]; push_cast; rfl
  refine ⟨(N + 1) * a, by nlinarith, (N + 1) * b, by nlinarith, ?_⟩
  have pa : (0 : ℝ) < a := by exact_mod_cast ha0
  have pN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [hq, share]
  push_cast
  rw [← mul_add, mul_div_mul_left _ _ pN.ne']

theorem share_near {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ m ≥ N, ∃ n ≥ N, |share m n - r| < ε := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show max 0 (r - ε) < min 1 (r + ε) from
    max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨m, hm, n, hn, h⟩ := share_any_rational (q := q)
    (by exact_mod_cast (le_max_left _ _).trans_lt hq)
    (by exact_mod_cast hq'.trans_le (min_le_left _ _)) N
  refine ⟨m, hm, n, hn, ?_⟩
  rw [h, abs_lt]
  constructor
  · linarith [le_max_right 0 (r - ε)]
  · linarith [min_le_right 1 (r + ε)]

/-- All entries are rational, so an irrational number is approached and not reached. -/
theorem share_rational (m n : ℕ) : ¬ Irrational (share m n) :=
  fun h => h ⟨(m : ℚ) / (m + n), by rw [share]; push_cast; rfl⟩

/-- The entries on the diagonal are `1/2`; `m/(m+n) < 1/2` needs `n > m`, and so there is no `N`
that serves all `m`: the limit `n → ∞` is not uniform in `m`. -/
theorem iterated_break :
    (∀ n : ℕ, 1 ≤ n → share n n = 1 / 2) ∧
    (∀ m n : ℕ, 1 ≤ m → (share m n < 1 / 2 ↔ m < n)) ∧
    ¬ ∃ N : ℕ, ∀ n ≥ N, ∀ m, 1 ≤ m → |share m n - 0| < 1 / 2 := by
  have half (n : ℕ) (hn : 1 ≤ n) : share n n = 1 / 2 := by
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    rw [share]; field_simp; norm_num
  refine ⟨half, fun m n hm => ?_, ?_⟩
  · have p : (0 : ℝ) < m := by exact_mod_cast hm
    rw [share, div_lt_div_iff₀ (by positivity) two_pos, ← Nat.cast_lt (α := ℝ)]
    constructor <;> intro h <;> linarith
  · rintro ⟨N, h⟩
    have h1 := h (N + 1) (by omega) (N + 1) (by omega)
    rw [half _ (by omega)] at h1
    norm_num at h1

end Arche.Lessons.First.W5Exchange.FalseLimits
