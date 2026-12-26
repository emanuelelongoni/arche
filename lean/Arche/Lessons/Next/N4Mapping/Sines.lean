import Arche.Lessons.Next.N4Mapping.Ascoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Powers, antiderivatives and sines on `[0, 1]`: where the powers have a common margin, why the
antiderivatives have a uniformly convergent subsequence, and why no subsequence of `sin (2^j π x)`
converges at every point.
-/

open Set Filter Topology MeasureTheory

namespace Arche.Lessons.Next.N4Mapping.Sines

open Ascoli (CommonMargin values)

/-- The interval `[0, 1]`. -/
abbrev J : Type := Icc (0 : ℝ) 1

/-! ### Step 1: the powers -/

/-- The power `x ↦ x^k` on `[0, 1]`. -/
def power (k : ℕ) : C(J, ℝ) := ⟨fun x => (x : ℝ) ^ k, by fun_prop⟩

/-- The powers `x^k` with `k ≥ 1`. -/
def powers : Set C(J, ℝ) := {f | ∃ k ≥ 1, f = power k}

/-- Step 1: for `x < 1` the slopes `k r^(k-1)` are bounded, and this gives a common margin. -/
theorem margin_of_lt {x : J} (hx : (x : ℝ) < 1) : CommonMargin powers x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have h0 : 0 < r := x.2.1.trans_lt hxr
  obtain ⟨C, hC⟩ := (tendsto_self_mul_const_pow_of_lt_one h0.le hr).bddAbove_range
  have slope (k : ℕ) (hk : 1 ≤ k) : k * r ^ (k - 1) ≤ |C| / r := by
    rw [le_div_iff₀ h0, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    exact (hC ⟨k, rfl⟩).trans (le_abs_self C)
  intro ε hε
  have near : ∀ᶠ y : J in 𝓝 x, (y : ℝ) < r ∧ |C| / r * |(y : ℝ) - x| < ε := by
    have c1 : Continuous fun y : J => (y : ℝ) := continuous_subtypeVal
    have c2 : Continuous fun y : J => |C| / r * |(y : ℝ) - x| := by fun_prop
    exact ((c1.tendsto x).eventually_lt_const hxr).and
      ((c2.tendsto x).eventually_lt_const (by simpa using hε))
  obtain ⟨U, hU, ho, hxU⟩ := _root_.eventually_nhds_iff.1 near
  refine ⟨U, ho, hxU, ?_⟩
  rintro y hy _ ⟨k, hk, rfl⟩
  obtain ⟨hyr, hd⟩ := hU y hy
  change dist ((y : ℝ) ^ k) ((x : ℝ) ^ k) < ε
  rw [Real.dist_eq]
  have hm : max |(y : ℝ)| |(x : ℝ)| ≤ r := by
    rw [abs_of_nonneg y.2.1, abs_of_nonneg x.2.1]; exact max_le hyr.le hxr.le
  calc |(y : ℝ) ^ k - (x : ℝ) ^ k| ≤ |(y : ℝ) - x| * k * max |(y : ℝ)| |(x : ℝ)| ^ (k - 1) :=
        abs_pow_sub_pow_le _ _ _
    _ ≤ |(y : ℝ) - x| * k * r ^ (k - 1) := by gcongr
    _ = k * r ^ (k - 1) * |(y : ℝ) - x| := by ring
    _ ≤ |C| / r * |(y : ℝ) - x| := by gcongr; exact slope k hk
    _ < ε := hd

/-- Step 1: at `1` there is no common margin. -/
theorem no_margin {x : J} (hx : (x : ℝ) = 1) : ¬ CommonMargin powers x := by
  intro h
  obtain ⟨U, ho, hxU, hU⟩ := h (1 / 2) (by norm_num)
  -- there is a point `y < 1` in `U`
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho x hxU
  let t : ℝ := max 0 (1 - δ / 2)
  have ht1 : t < 1 := max_lt one_pos (by linarith)
  let y : J := ⟨t, le_max_left _ _, ht1.le⟩
  have hy : y ∈ U := hb (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx, abs_sub_comm, abs_of_pos (by linarith)]
    linarith [le_max_right 0 (1 - δ / 2)])
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_left 0 (1 - δ / 2)) ht1
  obtain ⟨k, hk, hk1⟩ :=
    ((lim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and (eventually_ge_atTop 1)).exists
  have := hU y hy _ ⟨k, hk1, rfl⟩
  change dist (t ^ k) ((x : ℝ) ^ k) < 1 / 2 at this
  rw [hx, one_pow, Real.dist_eq, abs_sub_comm] at this
  linarith [le_abs_self (1 - t ^ k)]

/-! ### Step 2: the antiderivatives -/

/-- Step 2: a subsequence of the antiderivatives converges uniformly. -/
theorem antiderivatives {g : ℕ → ℝ → ℝ} (hg : ∀ k, ContinuousOn (g k) (Icc 0 1))
    (bd : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, g k x ∈ Icc (-1 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧
      TendstoUniformlyOn (fun k x => ∫ s in (0 : ℝ)..x, g (φ k) s) G atTop (Icc 0 1) := by
  have int (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (g k) volume 0 x :=
    ((hg k).mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have lip (k : ℕ) (x y : J) : dist (∫ s in (0 : ℝ)..x, g k s) (∫ s in (0 : ℝ)..y, g k s) ≤ dist x y := by
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (int k x.2) (int k y.2)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s hs => ?_).trans ?_
    · have h1 : s ∈ Icc (0 : ℝ) 1 := (ordConnected_Icc.uIcc_subset y.2 x.2) (uIoc_subset_uIcc hs)
      exact abs_le.2 (bd k s h1)
    · rw [one_mul]; rfl
  let G (k : ℕ) : C(J, ℝ) := ⟨fun x => ∫ s in (0 : ℝ)..x, g k s,
    Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => (lip k y x).trans_lt hy⟩⟩
  have marg (x : J) : CommonMargin (range G) x := fun ε hε =>
    ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε, by
      rintro y hy _ ⟨k, rfl⟩; exact (lip k y x).trans_lt hy⟩
  have vals (x : J) : IsCompact (closure (values (range G) x)) := by
    refine (isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ Metric.isClosed_closedBall)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have h := lip k x ⟨0, by simp⟩
    have h0 : dist x ⟨0, by simp⟩ = x := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg x.2.1]
    rw [intervalIntegral.integral_same, h0] at h
    exact h.trans x.2.2
  obtain ⟨φ, hφ, H, hH⟩ := (Ascoli.ascoli (range G)).2.1 marg vals G mem_range_self
  refine ⟨φ, hφ, fun t => H (projIcc 0 1 zero_le_one t),
    (H.continuous.comp continuous_projIcc).continuousOn, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hH ε hε] with k hk t ht
  rw [projIcc_of_mem zero_le_one ht]
  exact hk ⟨t, ht⟩

/-! ### Step 3: the sines -/

/-- The period `2^(1-j)` of `x ↦ sin (2^j π x)`. -/
noncomputable def period (j : ℕ) : ℝ := 2 / 2 ^ j

theorem period_pos (j : ℕ) : 0 < period j := by unfold period; positivity

/-- The wanted sign: at least `1/2` for even `i`, at most `-1/2` for odd `i`. -/
def Side (i : ℕ) (v : ℝ) : Prop := if Even i then 1 / 2 ≤ v else v ≤ -(1 / 2)

/-- In the first period, measured by an angle: `sin ≥ 1/2` between `π/6` and `5π/6`. -/
theorem sin_ge {θ : ℝ} (h1 : Real.pi / 6 ≤ θ) (h2 : θ ≤ 5 * Real.pi / 6) : 1 / 2 ≤ Real.sin θ := by
  rw [← Real.sin_pi_div_six]
  rcases le_total θ (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h1
  · rw [← Real.sin_pi_sub θ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)

/-- Step 3: the full period with the number `m` contains an interval with a third of the length on which
the sine has the wanted sign. -/
theorem third (i j : ℕ) (m : ℤ) : ∃ l, m * period j ≤ l ∧ l + period j / 3 ≤ (m + 1) * period j ∧
    ∀ x ∈ Icc l (l + period j / 3), Side i (Real.sin (2 ^ j * Real.pi * x)) := by
  have hP := period_pos j
  have hπ := Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ j * Real.pi := by positivity
  have full : 2 ^ j * Real.pi * period j = 2 * Real.pi := by unfold period; field_simp
  by_cases hi : Even i
  · refine ⟨m * period j + period j / 12, by linarith, by linarith, fun x hx => ?_⟩
    rw [Side, ite_eq_left hi, ← Real.sin_sub_int_mul_two_pi _ m]
    have h3 := mul_le_mul_of_nonneg_left hx.1 h2.le
    have h4 := mul_le_mul_of_nonneg_left hx.2 h2.le
    have e1 : 2 ^ j * Real.pi * (m * period j + period j / 12) = m * (2 * Real.pi) + Real.pi / 6 := by
      linear_combination (m + 1 / 12 : ℝ) * full
    have e2 : 2 ^ j * Real.pi * (m * period j + period j / 12 + period j / 3) =
        m * (2 * Real.pi) + 5 * Real.pi / 6 := by
      linear_combination (m + 5 / 12 : ℝ) * full
    exact sin_ge (by linarith) (by linarith)
  · refine ⟨m * period j + 7 * period j / 12, by linarith, by linarith, fun x hx => ?_⟩
    rw [Side, ite_eq_right hi, ← Real.sin_sub_int_mul_two_pi _ m]
    have h3 := mul_le_mul_of_nonneg_left hx.1 h2.le
    have h4 := mul_le_mul_of_nonneg_left hx.2 h2.le
    have e1 : 2 ^ j * Real.pi * (m * period j + 7 * period j / 12) =
        m * (2 * Real.pi) + 7 * Real.pi / 6 := by
      linear_combination (m + 7 / 12 : ℝ) * full
    have e2 : 2 ^ j * Real.pi * (m * period j + 7 * period j / 12 + period j / 3) =
        m * (2 * Real.pi) + 11 * Real.pi / 6 := by
      linear_combination (m + 11 / 12 : ℝ) * full
    have := sin_ge (θ := 2 ^ j * Real.pi * x - m * (2 * Real.pi) - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith

/-- Step 3: an interval with the length of two periods contains a full period, and in it an interval as
required. -/
theorem inside (i j : ℕ) (u : ℝ) : ∃ l, u ≤ l ∧ l + period j / 3 ≤ u + 2 * period j ∧
    ∀ x ∈ Icc l (l + period j / 3), Side i (Real.sin (2 ^ j * Real.pi * x)) := by
  have hP := period_pos j
  obtain ⟨l, h1, h2, h3⟩ := third i j ⌈u / period j⌉
  have h4 := (div_le_iff₀ hP).1 (Int.le_ceil (u / period j))
  have h5 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (u / period j)) hP
  rw [add_mul, div_mul_cancel₀ _ hP.ne'] at h5
  exact ⟨l, by linarith, by linarith, h3⟩

/-- Step 3 for a thin subsequence: at some point the values are alternately at least `1/2` and at most
`-1/2`. -/
theorem alternate {j : ℕ → ℕ} (h0 : 1 ≤ j 0) (gap : ∀ i, j i + 3 ≤ j (i + 1)) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∀ i, Side i (Real.sin (2 ^ j i * Real.pi * x)) := by
  obtain ⟨l₀, b0, b1, b2⟩ := third 0 (j 0) 0
  choose next n1 n2 n3 using fun i => inside i (j i)
  -- the left ends of the intervals `I_i`
  let L : ℕ → ℝ := fun i => Nat.rec l₀ (fun i u => next (i + 1) u) i
  have sign : ∀ i, ∀ x ∈ Icc (L i) (L i + period (j i) / 3),
      Side i (Real.sin (2 ^ j i * Real.pi * x)) := by
    rintro (_ | i)
    · exact b2
    · exact n3 (i + 1) (L i)
  -- two periods of the next function are shorter than `I_i`
  have short (i : ℕ) : 2 * period (j (i + 1)) ≤ period (j i) / 3 := by
    have h1 : (2 : ℝ) ^ (j i + 3) ≤ 2 ^ j (i + 1) := pow_le_pow_right₀ (by norm_num) (gap i)
    have h2 : period (j (i + 1)) ≤ period (j i) / 8 := by
      unfold period
      calc (2 : ℝ) / 2 ^ j (i + 1) ≤ 2 / 2 ^ (j i + 3) := by gcongr
        _ = 2 / 2 ^ j i / 8 := by rw [pow_add]; field_simp; norm_num
    linarith [period_pos (j i)]
  have nested : Antitone fun i => Icc (L i) (L i + period (j i) / 3) :=
    antitone_nat_of_succ_le fun i => Icc_subset_Icc (n1 (i + 1) (L i))
      ((n2 (i + 1) (L i)).trans (by linarith [short i]))
  have hx := ciSup_mem_iInter_Icc_of_antitone_Icc nested
    fun i => by linarith [period_pos (j i)]
  rw [mem_iInter] at hx
  refine ⟨_, ⟨?_, ?_⟩, fun i => sign i _ (hx i)⟩
  · refine le_trans ?_ (hx 0).1
    change 0 ≤ l₀
    simpa using b0
  · refine (hx 0).2.trans (b1.trans ?_)
    have h1 : (2 : ℝ) ^ 1 ≤ 2 ^ j 0 := pow_le_pow_right₀ (by norm_num) h0
    have : period (j 0) ≤ 1 := by
      unfold period; rw [div_le_one (by positivity)]; simpa using h1
    simpa using this

/-- Step 3: no subsequence of the sines converges at every point of `[0, 1]`. -/
theorem no_subsequence (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, ∃ v, Tendsto (fun i => Real.sin (2 ^ φ i * Real.pi * x)) atTop (𝓝 v) := by
  intro conv
  -- leave members out
  have thin (i : ℕ) : φ (3 * i + 1) + 3 ≤ φ (3 * (i + 1) + 1) := by
    have h1 := hφ (show 3 * i + 1 < 3 * i + 2 by omega)
    have h2 := hφ (show 3 * i + 2 < 3 * i + 3 by omega)
    have h3 := hφ (show 3 * i + 3 < 3 * (i + 1) + 1 by omega)
    omega
  obtain ⟨x, hx, side⟩ := alternate (j := fun i => φ (3 * i + 1)) (hφ.id_le 1) thin
  obtain ⟨v, hv⟩ := conv x hx
  have even : Tendsto (fun i : ℕ => 3 * (2 * i) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega : ∀ i : ℕ, i ≤ 3 * (2 * i) + 1) tendsto_id
  have odd : Tendsto (fun i : ℕ => 3 * (2 * i + 1) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega : ∀ i : ℕ, i ≤ 3 * (2 * i + 1) + 1) tendsto_id
  have h1 : 1 / 2 ≤ v := ge_of_tendsto' (hv.comp even) fun i => by
    have := side (2 * i)
    rwa [Side, ite_eq_left (even_two_mul i)] at this
  have h2 : v ≤ -(1 / 2) := le_of_tendsto' (hv.comp odd) fun i => by
    have := side (2 * i + 1)
    rwa [Side, ite_eq_right (Nat.not_even_two_mul_add_one i)] at this
  linarith

/-- `x.top.mapping.sines.solution`. (a) The powers `x^k`, `k ≥ 1`, have a common margin at `x` exactly
for `x < 1`. (b) The antiderivatives of continuous functions with values in `[-1, 1]` have a uniformly
convergent subsequence. (c) No subsequence of `sin (2^j π x)` converges at every point of `[0, 1]`. -/
theorem solution :
    (∀ x : J, CommonMargin powers x ↔ (x : ℝ) < 1) ∧
    (∀ g : ℕ → ℝ → ℝ, (∀ k, ContinuousOn (g k) (Icc 0 1)) →
      (∀ k, ∀ x ∈ Icc (0 : ℝ) 1, g k x ∈ Icc (-1 : ℝ) 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧
        TendstoUniformlyOn (fun k x => ∫ s in (0 : ℝ)..x, g (φ k) s) G atTop (Icc 0 1)) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ ∀ x ∈ Icc (0 : ℝ) 1, ∃ v,
        Tendsto (fun i => Real.sin (2 ^ φ i * Real.pi * x)) atTop (𝓝 v) :=
  ⟨fun x => ⟨fun h => x.2.2.lt_of_ne fun hx => no_margin hx h, margin_of_lt⟩,
    fun _ => antiderivatives, no_subsequence⟩

end Arche.Lessons.Next.N4Mapping.Sines
