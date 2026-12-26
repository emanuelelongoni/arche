import Arche.Lessons.Next.N4Mapping.Attempts
import Mathlib.Analysis.ODE.ExistUnique

/-!
Euler's polygons for `x' = F(t, x)` on `[a, a + h]` with the start `p`. They stay in the ball, they are
attempts in the sense of `Attempts.lean`, and so a subsequence converges to a solution. For the law
`x' = 3|x|^(2/3)` they only find the solution `0`.
-/

open Set Filter Topology Metric MeasureTheory

namespace Arche.Lessons.Next.N4Mapping.Polygons

open Arche.Lessons.Contractions.Picard (motion)
open Arche.Lessons.Contractions.Peano (integrand)
open Attempts (IsAttempts)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a h r M : ℝ} {p : E} {F : ℝ × E → E} {k : ℕ} {x : ℝ → E}

/-- The time `t_i = a + i h / k`. -/
noncomputable def time (a h : ℝ) (k i : ℕ) : ℝ := a + i * (h / k)

/-- Euler's polygon with `k` parts: it starts at `p`, and between `t_i` and `t_{i+1}` it moves with the
constant speed `F (t_i, x t_i)`. -/
structure IsPolygon (a h : ℝ) (p : E) (F : ℝ × E → E) (k : ℕ) (x : ℝ → E) : Prop where
  start : x a = p
  move : ∀ i < k, ∀ t ∈ Icc (time a h k i) (time a h k (i + 1)),
    x t = x (time a h k i) + (t - time a h k i) • F (time a h k i, x (time a h k i))

/-- The number `i < k` of the last of the times `t_0, …, t_{k-1}` that is not later than `s`. -/
noncomputable def last (a h : ℝ) (k : ℕ) (s : ℝ) : ℕ := min ⌊(s - a) / (h / k)⌋₊ (k - 1)

theorem time_zero : time a h k 0 = a := by simp [time]

theorem time_succ (i : ℕ) : time a h k (i + 1) = time a h k i + h / k := by
  simp only [time]; push_cast; ring

theorem time_end (hk : 0 < k) : time a h k k = a + h := by
  have : (k : ℝ) ≠ 0 := by positivity
  simp only [time]; field_simp

theorem time_mono (hh : 0 < h) {i j : ℕ} (hij : i ≤ j) : time a h k i ≤ time a h k j := by
  unfold time; gcongr

theorem time_mem (hh : 0 < h) (hk : 0 < k) {i : ℕ} (hi : i ≤ k) :
    time a h k i ∈ Icc a (a + h) := by
  have h1 := time_mono (a := a) (k := k) hh (Nat.zero_le i)
  have h2 := time_mono (a := a) (k := k) hh hi
  rw [time_zero] at h1
  rw [time_end hk] at h2
  exact ⟨h1, h2⟩

theorem last_lt (hk : 0 < k) (s : ℝ) : last a h k s < k := by unfold last; omega

theorem last_eq (hh : 0 < h) {i : ℕ} (hi : i < k) {s : ℝ}
    (hs : s ∈ Ico (time a h k i) (time a h k (i + 1))) : last a h k s = i := by
  have hd : 0 < h / k := div_pos hh (by exact_mod_cast (by omega : 0 < k))
  have h1 : (i : ℝ) ≤ (s - a) / (h / k) := by
    rw [le_div_iff₀ hd]; have := hs.1; unfold time at this; linarith
  have h2 : (s - a) / (h / k) < i + 1 := by
    rw [div_lt_iff₀ hd]; have := hs.2; unfold time at this; push_cast at this; linarith
  have : ⌊(s - a) / (h / k)⌋₊ = i := (Nat.floor_eq_iff (by linarith [(i.cast_nonneg : (0:ℝ) ≤ i)])).2 ⟨h1, h2⟩
  unfold last; omega

/-- Each time lies in the part with the number `last`. -/
theorem last_mem (hh : 0 < h) (hk : 0 < k) {s : ℝ} (hs : s ∈ Icc a (a + h)) :
    s ∈ Icc (time a h k (last a h k s)) (time a h k (last a h k s + 1)) := by
  have hd : 0 < h / k := div_pos hh (by exact_mod_cast hk)
  have h0 : 0 ≤ (s - a) / (h / k) := div_nonneg (by linarith [hs.1]) hd.le
  constructor
  · have h1 : ((last a h k s : ℕ) : ℝ) ≤ (s - a) / (h / k) :=
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
    rw [le_div_iff₀ hd] at h1
    unfold time; linarith
  · rcases le_total ⌊(s - a) / (h / k)⌋₊ (k - 1) with hl | hl
    · have h1 := Nat.lt_floor_add_one ((s - a) / (h / k))
      rw [div_lt_iff₀ hd] at h1
      rw [last, min_eq_left hl]
      unfold time; push_cast; linarith
    · rw [last, min_eq_right hl, Nat.sub_add_cancel hk, time_end hk]
      exact hs.2

/-! ### There is such a polygon -/

/-- The corners of the polygon. -/
noncomputable def corner (a h : ℝ) (p : E) (F : ℝ × E → E) (k : ℕ) : ℕ → E
  | 0 => p
  | i + 1 => corner a h p F k i + (h / k) • F (time a h k i, corner a h p F k i)

/-- The polygon through the corners. -/
noncomputable def euler (a h : ℝ) (p : E) (F : ℝ × E → E) (k : ℕ) (t : ℝ) : E :=
  corner a h p F k (last a h k t) + (t - time a h k (last a h k t)) •
    F (time a h k (last a h k t), corner a h p F k (last a h k t))

theorem euler_isPolygon (hh : 0 < h) (hk : 0 < k) : IsPolygon a h p F k (euler a h p F k) := by
  have hd : 0 < h / k := div_pos hh (by exact_mod_cast hk)
  have at_corner : ∀ i < k, euler a h p F k (time a h k i) = corner a h p F k i := by
    intro i hi
    rw [euler, last_eq hh hi ⟨le_rfl, by rw [time_succ]; linarith⟩, sub_self, zero_smul, add_zero]
  refine ⟨by simpa [time_zero, corner] using at_corner 0 hk, fun i hi t ht => ?_⟩
  rw [at_corner i hi]
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [euler, last_eq hh hi ⟨ht.1, hlt⟩]
  · have hc : corner a h p F k i + (time a h k (i + 1) - time a h k i) •
        F (time a h k i, corner a h p F k i) = corner a h p F k (i + 1) := by
      rw [time_succ, add_sub_cancel_left, corner]
    rw [hc]
    rcases (Nat.succ_le_of_lt hi).lt_or_eq with h1 | h1
    · exact at_corner _ h1
    · have hl : last a h k (time a h k (i + 1)) = i := by
        have : ⌊(time a h k (i + 1) - a) / (h / k)⌋₊ = i + 1 := by
          rw [time, add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne', Nat.floor_natCast]
        rw [last, this]; omega
      rw [euler, hl, hc]

/-! ### Step 1 -/

namespace IsPolygon

/-- Step 1: the polygon moves at most with the speed `M`, so its corners stay in the ball. -/
theorem corner_dist (P : IsPolygon a h p F k x) (hh : 0 < h) (hk : 0 < k) (size : M * h ≤ r) (hM : 0 ≤ M)
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) :
    ∀ i ≤ k, ‖x (time a h k i) - p‖ ≤ M * (time a h k i - a) := by
  intro i
  induction i with
  | zero => intro _; simp [time_zero, P.start]
  | succ i ih =>
    intro hi
    have hm := time_mem (a := a) hh hk (Nat.le_of_succ_le hi)
    have hx := ih (Nat.le_of_succ_le hi)
    have hB : x (time a h k i) ∈ closedBall p r := by
      rw [mem_closedBall, dist_eq_norm]
      exact hx.trans ((mul_le_mul_of_nonneg_left (by linarith [hm.2]) hM).trans size)
    have hle := time_mono (a := a) (k := k) hh (Nat.le_succ i)
    rw [P.move i hi _ ⟨hle, le_rfl⟩, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hle)]
    have := mul_le_mul_of_nonneg_left (bd _ hm _ hB) (sub_nonneg.2 hle)
    linarith

theorem corner_mem (P : IsPolygon a h p F k x) (hh : 0 < h) (hk : 0 < k) (size : M * h ≤ r) (hM : 0 ≤ M)
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) {i : ℕ} (hi : i ≤ k) :
    x (time a h k i) ∈ closedBall p r := by
  rw [mem_closedBall, dist_eq_norm]
  exact (P.corner_dist hh hk size hM bd i hi).trans
    ((mul_le_mul_of_nonneg_left (by linarith [(time_mem (a := a) hh hk hi).2]) hM).trans size)

/-- Step 1: since the last corner the polygon has moved by at most `M (s - σ(s))`. -/
theorem since_last (P : IsPolygon a h p F k x) (hh : 0 < h) (hk : 0 < k) (size : M * h ≤ r) (hM : 0 ≤ M)
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) {s : ℝ} (hs : s ∈ Icc a (a + h)) :
    ‖x s - x (time a h k (last a h k s))‖ ≤ M * (s - time a h k (last a h k s)) := by
  have hl := last_lt (a := a) (h := h) hk s
  have hm := last_mem hh hk hs
  rw [P.move _ hl s hm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hm.1), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (bd _ (time_mem hh hk hl.le) _ (P.corner_mem hh hk size hM bd hl.le)) (sub_nonneg.2 hm.1)

/-- Step 1: the polygon stays in the ball. -/
theorem stays (P : IsPolygon a h p F k x) (hh : 0 < h) (hk : 0 < k) (size : M * h ≤ r) (hM : 0 ≤ M)
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) :
    MapsTo x (Icc a (a + h)) (closedBall p r) := by
  intro s hs
  rw [mem_closedBall, dist_eq_norm]
  have h1 := P.since_last hh hk size hM bd hs
  have h2 := P.corner_dist hh hk size hM bd _ (last_lt (a := a) (h := h) hk s).le
  have h3 := norm_sub_le_norm_sub_add_norm_sub (x s) (x (time a h k (last a h k s))) p
  have h4 := mul_le_mul_of_nonneg_left (show s - a ≤ h by linarith [hs.2]) hM
  linarith

/-- Step 1: the speed `F (σ(s), x (σ(s)))` at the last corner. -/
noncomputable def speed (a h : ℝ) (F : ℝ × E → E) (k : ℕ) (x : ℝ → E) (s : ℝ) : E :=
  F (time a h k (last a h k s), x (time a h k (last a h k s)))

/-- In one part the speed is constant. -/
theorem piece [CompleteSpace E] (P : IsPolygon a h p F k x) (hh : 0 < h) {i : ℕ} (hi : i < k) {t : ℝ}
    (ht : t ∈ Icc (time a h k i) (time a h k (i + 1))) :
    IntervalIntegrable (speed a h F k x) volume (time a h k i) t ∧
      x t = x (time a h k i) + ∫ s in time a h k i..t, speed a h F k x s := by
  have eq : EqOn (fun _ => F (time a h k i, x (time a h k i))) (speed a h F k x)
      (Ioo (time a h k i) t) := by
    intro s hs
    simp only [speed, last_eq hh hi ⟨hs.1.le, hs.2.trans_le ht.2⟩]
  constructor
  · exact (intervalIntegrable_const).congr_uIoo (by rwa [uIoo_of_le ht.1])
  · rw [← intervalIntegral.integral_congr_Ioo_of_le ht.1 eq, intervalIntegral.integral_const]
    exact P.move i hi t ht

/-- Step 1: the integral formula at the corners. -/
theorem formula_corner [CompleteSpace E] (P : IsPolygon a h p F k x) (hh : 0 < h) : ∀ i ≤ k,
    IntervalIntegrable (speed a h F k x) volume a (time a h k i) ∧
      x (time a h k i) = p + ∫ s in a..time a h k i, speed a h F k x s := by
  intro i
  induction i with
  | zero => intro _; simp [time_zero, P.start]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨h3, h4⟩ := P.piece hh hi ⟨time_mono hh (Nat.le_succ i), le_rfl⟩
    exact ⟨h1.trans h3, by
      rw [h4, h2, add_assoc, intervalIntegral.integral_add_adjacent_intervals h1 h3]⟩

/-- Step 1: `x(t) = p + ∫ F (σ(s), x (σ(s))) ds`. -/
theorem formula [CompleteSpace E] (P : IsPolygon a h p F k x) (hh : 0 < h) (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Icc a (a + h)) : IntervalIntegrable (speed a h F k x) volume a t ∧
      x t = p + ∫ s in a..t, speed a h F k x s := by
  have hl := last_lt (a := a) (h := h) hk t
  obtain ⟨h1, h2⟩ := P.formula_corner hh _ hl.le
  obtain ⟨h3, h4⟩ := P.piece hh hl (last_mem hh hk ht)
  exact ⟨h1.trans h3, by
    rw [h4, h2, add_assoc, intervalIntegral.integral_add_adjacent_intervals h1 h3]⟩

theorem continuousOn [CompleteSpace E] (P : IsPolygon a h p F k x) (hh : 0 < h) (hk : 0 < k) :
    ContinuousOn x (Icc a (a + h)) := by
  have hab : a ≤ a + h := by linarith
  have c := intervalIntegral.continuousOn_primitive_interval'
    (P.formula hh hk (right_mem_Icc.2 hab)).1 left_mem_uIcc
  rw [uIcc_of_le hab] at c
  exact (continuousOn_const.add c).congr fun t ht => (P.formula hh hk ht).2

end IsPolygon

/-- The greatest difference (as a least upper bound) of the values of `F` at two points of
`[a, a + h] × B` with a distance in time of at most `δ` and in place of at most `ρ`. -/
noncomputable def eta (a h : ℝ) (p : E) (r : ℝ) (F : ℝ × E → E) (δ ρ : ℝ) : ℝ :=
  sSup {d | ∃ z ∈ Icc a (a + h) ×ˢ closedBall p r, ∃ w ∈ Icc a (a + h) ×ˢ closedBall p r,
    |z.1 - w.1| ≤ δ ∧ ‖z.2 - w.2‖ ≤ ρ ∧ d = ‖F z - F w‖}

omit [NormedSpace ℝ E] in
theorem le_eta (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) {δ ρ : ℝ}
    {z w : ℝ × E} (hz : z ∈ Icc a (a + h) ×ˢ closedBall p r) (hw : w ∈ Icc a (a + h) ×ˢ closedBall p r)
    (h1 : |z.1 - w.1| ≤ δ) (h2 : ‖z.2 - w.2‖ ≤ ρ) : ‖F z - F w‖ ≤ eta a h p r F δ ρ := by
  refine le_csSup ⟨M + M, ?_⟩ ⟨z, hz, w, hw, h1, h2, rfl⟩
  rintro _ ⟨z, hz, w, hw, -, -, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (bd _ hz.1 _ hz.2) (bd _ hw.1 _ hw.2))

omit [NormedSpace ℝ E] in
/-- Step 1: the greatest differences tend to `0`, because `F` is uniformly continuous. -/
theorem eta_tendsto [ProperSpace E] (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r)) {δ ρ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun k => eta a h p r F (δ k) (ρ k)) atTop (𝓝 0) := by
  have uc := (isCompact_Icc.prod (isCompact_closedBall p r)).uniformContinuousOn_of_continuous cf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, near⟩ := Metric.uniformContinuousOn_iff.1 uc (ε / 2) (half_pos hε)
  filter_upwards [hδ.eventually_lt_const hc, hρ.eventually_lt_const hc] with k h1 h2
  have h0 : 0 ≤ eta a h p r F (δ k) (ρ k) :=
    Real.sSup_nonneg (by rintro _ ⟨z, -, w, -, -, -, rfl⟩; exact norm_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine lt_of_le_of_lt (Real.sSup_le ?_ (half_pos hε).le) (half_lt_self hε)
  rintro _ ⟨z, hz, w, hw, h3, h4, rfl⟩
  rw [← dist_eq_norm]
  refine (near z hz w hw ?_).le
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
  exact ⟨h3.trans_lt h1, h4.trans_lt h2⟩

/-- Step 1, part (a): the polygons with `1, 2, 3, …` parts are attempts, with the errors `h η_k`. -/
theorem polygons_are_attempts [ProperSpace E] (hh : 0 < h) (size : M * h ≤ r) (hM : 0 ≤ M)
    (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) {X : ℕ → ℝ → E}
    (hX : ∀ k, IsPolygon a h p F (k + 1) (X k)) :
    IsAttempts a h p r F X
      fun k => h * eta a h p r F (h / (k + 1 : ℕ)) (M * (h / (k + 1 : ℕ))) := by
  have maps := fun k => (hX k).stays hh k.succ_pos size hM bd
  have cont := fun k => (hX k).continuousOn hh k.succ_pos
  refine ⟨cont, maps, ?_, fun k t ht => ?_⟩
  · have part : Tendsto (fun k : ℕ => h / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat h).comp (tendsto_add_atTop_nat 1)
    simpa using (eta_tendsto cf part (by simpa using part.const_mul M)).const_mul h
  · obtain ⟨int, eq⟩ := (hX k).formula hh k.succ_pos ht
    have int' : IntervalIntegrable (fun s => F (s, X k s)) volume a t :=
      Contractions.Gronwall.integ (integrand cf ⟨cont k, maps k⟩) ht
    rw [eq, add_sub_cancel_left, ← intervalIntegral.integral_sub int int']
    have key : ∀ s ∈ uIoc a t, ‖IsPolygon.speed a h F (k + 1) (X k) s - F (s, X k s)‖ ≤
        eta a h p r F (h / (k + 1 : ℕ)) (M * (h / (k + 1 : ℕ))) := by
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      have hs' : s ∈ Icc a (a + h) := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hl := last_lt (a := a) (h := h) k.succ_pos s
      have hm := last_mem hh k.succ_pos hs'
      rw [time_succ] at hm
      have hσ := time_mem (a := a) hh k.succ_pos hl.le
      have gap : s - time a h (k + 1) (last a h (k + 1) s) ≤ h / (k + 1 : ℕ) := by linarith [hm.2]
      refine le_eta bd (mk_mem_prod hσ (maps k hσ)) (mk_mem_prod hs' (maps k hs')) ?_ ?_
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hm.1)]
        exact gap
      · rw [norm_sub_rev]
        exact ((hX k).since_last hh k.succ_pos size hM bd hs').trans (mul_le_mul_of_nonneg_left gap hM)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const key).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sSup_nonneg ?_)
    · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    · rintro _ ⟨z, -, w, -, -, -, rfl⟩; exact norm_nonneg _

/-- The theorem of Picard and Lindelöf, uniqueness on the whole interval, from Mathlib. -/
theorem unique {L : ℝ} (hL : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r,
      ‖F (t, z) - F (t, w)‖ ≤ L * ‖z - w‖) {x y : ℝ → E}
    (hx : motion a (a + h) p r F x) (hy : motion a (a + h) p r F y) : EqOn y x (Icc a (a + h)) := by
  have cont {x : ℝ → E} (hx : motion a (a + h) p r F x) : ContinuousOn x (Icc a (a + h)) :=
    fun t ht => (hx.2.2 t ht).continuousWithinAt
  have right {x : ℝ → E} (hx : motion a (a + h) p r F x) (t : ℝ) (ht : t ∈ Ico a (a + h)) :
      HasDerivWithinAt x (F (t, x t)) (Ici t) t :=
    ((hx.2.2 t (Ico_subset_Icc_self ht)).mono (Icc_subset_Icc_left ht.1)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE ht.2)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t z => F (t, z)) (s := fun _ => closedBall p r)
    (K := L.toNNReal) (fun t ht => ?_) (cont hy) (right hy) (fun t ht => hy.1 (Ico_subset_Icc_self ht))
    (cont hx) (right hx) (fun t ht => hx.1 (Ico_subset_Icc_self ht)) (hy.2.1.trans hx.2.1.symm)
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (hL t (Ico_subset_Icc_self ht) z hz w hw).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _))

/-! ### Step 3: the special law -/

/-- The law `x' = 3|x|^(2/3)`. -/
noncomputable def law (z : ℝ × ℝ) : ℝ := 3 * |z.2| ^ (2 / 3 : ℝ)

/-- Step 3: each polygon for the special law stays at `0`. -/
theorem law_polygon (hk : 0 < k) {x : ℝ → ℝ} (P : IsPolygon 0 1 0 law k x) :
    ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := by
  have rest : ∀ s, law (s, 0) = 0 := fun s => by
    simp [law, Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num)]
  have corners : ∀ i ≤ k, x (time 0 1 k i) = 0 := by
    intro i
    induction i with
    | zero => intro _; rw [time_zero, P.start]
    | succ i ih =>
      intro hi
      rw [P.move i hi _ ⟨time_mono one_pos (Nat.le_succ i), le_rfl⟩, ih (Nat.le_of_succ_le hi), rest]
      simp
  intro t ht
  have hl := last_lt (a := 0) (h := 1) hk t
  rw [P.move _ hl t (last_mem one_pos hk (by simpa using ht)), corners _ hl.le, rest]
  simp

/-- The special law fits the hypotheses for the ball with the radius `27` and `M = 27`. -/
theorem law_fits : Continuous law ∧ ∀ t : ℝ, ∀ z ∈ closedBall (0 : ℝ) 27, ‖law (t, z)‖ ≤ 27 := by
  refine ⟨continuous_const.mul ((continuous_abs.comp continuous_snd).rpow_const
    fun _ => Or.inr (by norm_num)), fun t z hz => ?_⟩
  have hz : |z| ≤ 27 := by simpa using hz
  have h1 : |z| ^ (2 / 3 : ℝ) ≤ 27 ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg z) hz (by norm_num)
  have h2 : (27 : ℝ) ^ (2 / 3 : ℝ) = 9 := by
    rw [show (27 : ℝ) = 3 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [Real.norm_of_nonneg (by unfold law; positivity)]
  unfold law
  linarith

/-- Both `0` and `t³` are solutions for the special law. -/
theorem law_solutions : motion 0 1 0 27 law (fun _ => 0) ∧ motion 0 1 0 27 law fun t => t ^ 3 := by
  refine ⟨⟨fun _ _ => by simp, rfl, fun t _ => ?_⟩, ⟨fun t ht => ?_, by simp, fun t ht => ?_⟩⟩
  · have : law (t, 0) = 0 := by simp [law, Real.zero_rpow (show (2 / 3 : ℝ) ≠ 0 by norm_num)]
    simpa [this] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)
  · have : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have h0 : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg h0]
    linarith
  · have : law (t, t ^ 3) = 3 * t ^ 2 := by
      have h0 : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
      simp only [law]
      rw [abs_of_nonneg h0, ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.1, ← Real.rpow_natCast t 2]
      norm_num
    rw [this]
    simpa using (hasDerivAt_pow 3 t).hasDerivWithinAt

/-- `x.top.mapping.polygons.solution`, with `ℝⁿ` replaced by any normed space whose closed balls are
compact. For each `k ≥ 1` there is a polygon with `k` parts. (a) The polygons stay in the ball and are
attempts. (b) A subsequence converges uniformly, and limits of subsequences are solutions; if moreover
`|F(t,z) - F(t,w)| ≤ L|z - w|`, there is exactly one solution, and all polygons converge to it uniformly.
(c) For the law `x' = 3|x|^(2/3)` on `[0, 1]` with the start `0`, both `0` and `t³` are solutions, and
every polygon is constant `0`. -/
theorem solution [ProperSpace E] (hh : 0 < h) (hr : 0 ≤ r) (size : M * h ≤ r)
    (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) :
    (∀ k, 0 < k → ∃ x, IsPolygon a h p F k x) ∧
    (∀ X : ℕ → ℝ → E, (∀ k, IsPolygon a h p F (k + 1) (X k)) →
      ((∀ k, MapsTo (X k) (Icc a (a + h)) (closedBall p r)) ∧ ∃ e, IsAttempts a h p r F X e) ∧
      ((∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, motion a (a + h) p r F x ∧
          TendstoUniformlyOn (fun k => X (φ k)) x atTop (Icc a (a + h))) ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
          TendstoUniformlyOn (fun k => X (φ k)) x atTop (Icc a (a + h)) →
            motion a (a + h) p r F x) ∧
      ∀ L : ℝ, (∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r,
          ‖F (t, z) - F (t, w)‖ ≤ L * ‖z - w‖) →
        ∃ x, motion a (a + h) p r F x ∧
          (∀ y, motion a (a + h) p r F y → EqOn y x (Icc a (a + h))) ∧
          TendstoUniformlyOn X x atTop (Icc a (a + h))) ∧
    (motion 0 1 0 27 law (fun _ => 0) ∧ (motion 0 1 0 27 law fun t => t ^ 3) ∧
      ∀ k, 0 < k → ∀ x, IsPolygon 0 1 0 law k x → ∀ t ∈ Icc (0 : ℝ) 1, x t = 0) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (bd a (left_mem_Icc.2 (by linarith)) p (mem_closedBall_self hr))
  refine ⟨fun k hk => ⟨_, euler_isPolygon hh hk⟩, fun X hX => ?_,
    law_solutions.1, law_solutions.2, fun k hk x => law_polygon hk⟩
  have A := polygons_are_attempts hh size hM cf bd hX
  -- Step 2: the theorem on attempts
  obtain ⟨ha, hb, hc⟩ := (Attempts.attempts hh cf).1 X _ A
  obtain ⟨φ, hφ, x, hx⟩ := ha
  have mx := hb φ hφ x hx
  refine ⟨⟨A.maps, _, A⟩, ⟨⟨φ, hφ, x, mx, hx⟩, hb⟩, fun L hL => ?_⟩
  have uniq := fun y (hy : motion a (a + h) p r F y) => unique hL mx hy
  exact ⟨x, mx, uniq, hc x mx uniq⟩

end Arche.Lessons.Next.N4Mapping.Polygons
