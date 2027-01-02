import Arche.Lessons.Next.N4Mapping.Attempts
import Arche.Lessons.Next.N4Mapping.PolygonsShared
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Euler's polygons for `x' = F(t, x)` on `[a, a + h]` with the start `p`. They stay in the ball, they are
attempts in the sense of `Attempts.lean`, and so a subsequence converges to a solution. If the law does
not increase with the place, there is only one solution, and all polygons converge to it. For the law
`x' = 2√|x|` they only find the solution `0`.
-/

open Set Filter Topology Metric MeasureTheory

namespace Arche.Lessons.Next.N4Mapping.Polygons

open Arche.Lessons.Contractions.Picard (motion)
open Arche.Lessons.Contractions.Peano (integrand)
open Attempts (IsAttempts)
open PolygonsShared

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a h r M : ℝ} {p : E} {F : ℝ × E → E} {k : ℕ} {x : ℝ → E}

/-- Euler's polygon with `k` parts: it starts at `p`, and between `t_i` and `t_{i+1}` it moves with the
constant speed `F (t_i, x t_i)`. -/
structure IsPolygon (a h : ℝ) (p : E) (F : ℝ × E → E) (k : ℕ) (x : ℝ → E) : Prop where
  start : x a = p
  move : ∀ i < k, ∀ t ∈ Icc (time a h k i) (time a h k (i + 1)),
    x t = x (time a h k i) + (t - time a h k i) • F (time a h k i, x (time a h k i))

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

/-! ### Step 3: laws that do not increase with the place -/

/-- Step 3: if `F(t, ·)` does not increase, the square `u = (x - y)²` of the difference of two solutions
does not increase, so `u = 0`. -/
theorem falling_unique {a h p r : ℝ} {F : ℝ × ℝ → ℝ}
    (fall : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r, z ≤ w → F (t, w) ≤ F (t, z))
    {x y : ℝ → ℝ} (hx : motion a (a + h) p r F x) (hy : motion a (a + h) p r F y) :
    EqOn y x (Icc a (a + h)) := by
  have du : ∀ t ∈ Icc a (a + h), HasDerivWithinAt (fun t => (x t - y t) ^ 2)
      (2 * (x t - y t) * (F (t, x t) - F (t, y t))) (Icc a (a + h)) t := fun t ht => by
    simpa using ((hx.2.2 t ht).fun_sub (hy.2.2 t ht)).fun_pow 2
  -- the two factors have opposite signs, or one of them is `0`
  have sign : ∀ t ∈ Icc a (a + h), 2 * (x t - y t) * (F (t, x t) - F (t, y t)) ≤ 0 := fun t ht => by
    rcases le_total (x t) (y t) with h | h
    · have := fall t ht _ (hx.1 ht) _ (hy.1 ht) h
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have := fall t ht _ (hy.1 ht) _ (hx.1 ht) h
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have anti : AntitoneOn (fun t => (x t - y t) ^ 2) (Icc a (a + h)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (du t ht).continuousWithinAt)
      (fun t ht => (du t (interior_subset ht)).mono interior_subset)
      fun t ht => sign t (interior_subset ht)
  intro t ht
  have h1 := anti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [hx.2.1, hy.2.1, sub_self] at h1
  have h2 : (x t - y t) ^ 2 = 0 := le_antisymm (by simpa using h1) (sq_nonneg _)
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h2]

/-- The emptying law `x' = -2√(max(x, 0))`. -/
noncomputable def drain (z : ℝ × ℝ) : ℝ := -2 * √(max z.2 0)

theorem drain_continuous : Continuous drain :=
  continuous_const.mul (continuous_snd.max continuous_const).sqrt

theorem drain_falls (t : ℝ) {z w : ℝ} (h : z ≤ w) : drain (t, w) ≤ drain (t, z) := by
  have := Real.sqrt_le_sqrt (max_le_max_right 0 h)
  simp only [drain]
  linarith

/-- Step 3: near `0` the difference `2√x` is more than `L x`, so no number `L` as in (b) exists. -/
theorem drain_no_bound {p r : ℝ} (h0 : (0 : ℝ) ∈ interior (closedBall p r)) (t : ℝ) :
    ¬ ∃ L : ℝ, ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r,
      ‖drain (t, z) - drain (t, w)‖ ≤ L * ‖z - w‖ := by
  rintro ⟨L, hL⟩
  obtain ⟨ε, hε, near⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  -- the place `x = c²` with `c² < ε` and `L c < 2`
  obtain ⟨c, hc, h1, h2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 < ε ∧ L * c < 2 := by
    have l1 : Tendsto (fun c : ℝ => c ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun c : ℝ => L * c) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul L).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨c, h1, h2, h3⟩ := ((l1.eventually_lt_const hε).and
      ((l2.eventually_lt_const two_pos).and self_mem_nhdsWithin)).exists
    exact ⟨c, h3, h1, h2⟩
  have hB : c ^ 2 ∈ closedBall p r := near (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]; exact h1)
  have key := hL _ hB _ (interior_subset h0)
  have e : drain (t, c ^ 2) - drain (t, 0) = -(2 * c) := by
    simp [drain, max_eq_left (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [e, sub_zero, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at key
  nlinarith

/-- Step 3: on the ball `[-19, 21]` the emptying law is bounded by `2√21 < 10`. -/
theorem drain_bound (t : ℝ) : ∀ z ∈ closedBall (1 : ℝ) 20, ‖drain (t, z)‖ ≤ 10 := by
  intro z hz
  rw [Real.closedBall_eq_Icc] at hz
  have h1 : √(max z 0) ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact max_le (by linarith [hz.2]) (by norm_num)
  rw [drain, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  norm_num
  linarith

/-- The solution that starts at `1`: `(1 - t)²` until the time `1`, and `0` after that. -/
noncomputable def emptying (t : ℝ) : ℝ := if t ≤ 1 then (1 - t) ^ 2 else 0

theorem emptying_late {t : ℝ} (h : 1 ≤ t) : emptying t = 0 := by
  unfold emptying
  split_ifs with h'
  · rw [le_antisymm h' h]; norm_num
  · rfl

/-- Step 3: this function is differentiable, also at `1`, and it satisfies the law. -/
theorem emptying_solves (t : ℝ) : HasDerivAt emptying (drain (t, emptying t)) t := by
  have early : ∀ s ≤ 1, emptying s = (1 - s) ^ 2 := fun s hs => ite_eq_left hs
  have square : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).fun_pow 2
  have rest : drain (t, 0) = 0 := by simp [drain]
  rcases lt_trichotomy t 1 with h | rfl | h
  · have e : drain (t, emptying t) = -2 * (1 - t) := by
      rw [early t h.le, drain, max_eq_left (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [e]
    refine square.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs using early s (le_of_lt hs)
  · -- both one-sided derivatives are `0`
    rw [emptying_late le_rfl, rest, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    rw [sub_self, mul_zero] at square
    exact (square.hasDerivWithinAt.congr (fun s hs => early s hs) (early 1 le_rfl)).union
      ((hasDerivWithinAt_const 1 _ (0 : ℝ)).congr (fun s hs => emptying_late hs) (emptying_late le_rfl))
  · rw [emptying_late h.le, rest]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs using emptying_late (le_of_lt hs)

theorem emptying_motion : motion 0 (0 + 2) 1 20 drain emptying := by
  refine ⟨fun t ht => ?_, by norm_num [emptying], fun t _ => (emptying_solves t).hasDerivWithinAt⟩
  rw [Real.closedBall_eq_Icc]
  unfold emptying
  split_ifs with h
  · constructor <;> nlinarith [ht.1]
  · norm_num

/-! ### Step 4: the special law -/

/-- The law `x' = 2√|x|`. -/
noncomputable def law (z : ℝ × ℝ) : ℝ := 2 * √|z.2|

theorem law_rest (t : ℝ) : law (t, 0) = 0 := by simp [law]

/-- Step 4: each polygon for the special law stays at `0`. -/
theorem law_polygon (hk : 0 < k) {x : ℝ → ℝ} (P : IsPolygon 0 1 0 law k x) :
    ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := by
  have corners : ∀ i ≤ k, x (time 0 1 k i) = 0 := by
    intro i
    induction i with
    | zero => intro _; rw [time_zero, P.start]
    | succ i ih =>
      intro hi
      rw [P.move i hi _ ⟨time_mono one_pos (Nat.le_succ i), le_rfl⟩, ih (Nat.le_of_succ_le hi), law_rest]
      simp
  intro t ht
  have hl := last_lt (a := 0) (h := 1) hk t
  rw [P.move _ hl t (last_mem one_pos hk (by simpa using ht)), corners _ hl.le, law_rest]
  simp

/-- Step 4: the special law fits the hypotheses for `r = 4`, with `M = 4` and `h = 1`. -/
theorem law_fits : Continuous law ∧ ∀ t : ℝ, ∀ z ∈ closedBall (0 : ℝ) 4, ‖law (t, z)‖ ≤ 4 := by
  refine ⟨continuous_const.mul continuous_snd.abs.sqrt, fun t z hz => ?_⟩
  have hz : |z| ≤ 4 := by simpa using hz
  have h1 : √|z| ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  rw [Real.norm_of_nonneg (by unfold law; positivity)]
  unfold law
  linarith

/-- Both `0` and `t²` are solutions for the special law. -/
theorem law_solutions : motion 0 1 0 4 law (fun _ => 0) ∧ motion 0 1 0 4 law fun t => t ^ 2 := by
  refine ⟨⟨fun _ _ => by simp, rfl, fun t _ => ?_⟩, ⟨fun t ht => ?_, by simp, fun t ht => ?_⟩⟩
  · simpa [law_rest] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)
  · have : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sq_nonneg t)]
    linarith
  · have : law (t, t ^ 2) = 2 * t := by
      simp only [law]
      rw [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1]
    rw [this]
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt

/-- `x.top.mapping.polygons.solution`, with `ℝⁿ` replaced in (a) and (b) by any normed space whose closed
balls are compact. For each `k ≥ 1` there is a polygon with `k` parts. (a) The polygons stay in the ball
and are attempts. (b) A subsequence converges uniformly, and limits of subsequences are solutions; if
moreover `|F(t,z) - F(t,w)| ≤ L|z - w|`, there is exactly one solution, and all polygons converge to it
uniformly. (c) The last also holds if `n = 1` and `F(t, ·)` does not increase. The law `-2√(max(x, 0))` is
of this kind and has no such `L` if `0` is an inner point of the ball. For `[0, 2]`, the start `1` and
`r = 20` it is bounded by `10`, its only solution is `emptying`, and all polygons converge to it. (d) The
law `2√|x|` on `[0, 1]` with the start `0` and `r = 4` is bounded by `4`; both `0` and `t²` are solutions,
and every polygon is constant `0`. -/
theorem solution [ProperSpace E] (hh : 0 < h) (hr : 0 ≤ r) (size : M * h ≤ r)
    (cf : ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) :
    (∀ k, 0 < k → ∃ x, IsPolygon a h p F k x) ∧
    -- (a) and (b)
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
    -- (c)
    ((∀ (a h r M p : ℝ) (F : ℝ × ℝ → ℝ), 0 < h → 0 ≤ r → M * h ≤ r →
        ContinuousOn F (Icc a (a + h) ×ˢ closedBall p r) →
        (∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) →
        (∀ t ∈ Icc a (a + h), ∀ z ∈ closedBall p r, ∀ w ∈ closedBall p r, z ≤ w → F (t, w) ≤ F (t, z)) →
        ∃ x, motion a (a + h) p r F x ∧
          (∀ y, motion a (a + h) p r F y → EqOn y x (Icc a (a + h))) ∧
          ∀ X : ℕ → ℝ → ℝ, (∀ k, IsPolygon a h p F (k + 1) (X k)) →
            TendstoUniformlyOn X x atTop (Icc a (a + h))) ∧
      (Continuous drain ∧ ∀ t z w : ℝ, z ≤ w → drain (t, w) ≤ drain (t, z)) ∧
      (∀ p r : ℝ, (0 : ℝ) ∈ interior (closedBall p r) → ∀ t, ¬ ∃ L : ℝ, ∀ z ∈ closedBall p r,
        ∀ w ∈ closedBall p r, ‖drain (t, z) - drain (t, w)‖ ≤ L * ‖z - w‖) ∧
      (∀ t, ∀ z ∈ closedBall (1 : ℝ) 20, ‖drain (t, z)‖ ≤ 10) ∧
      motion 0 2 1 20 drain emptying ∧
      (∀ y, motion 0 2 1 20 drain y → EqOn y emptying (Icc 0 2)) ∧
      ∀ X : ℕ → ℝ → ℝ, (∀ k, IsPolygon 0 2 1 drain (k + 1) (X k)) →
        TendstoUniformlyOn X emptying atTop (Icc 0 2)) ∧
    -- (d)
    ((Continuous law ∧ ∀ t : ℝ, ∀ z ∈ closedBall (0 : ℝ) 4, ‖law (t, z)‖ ≤ 4) ∧
      motion 0 1 0 4 law (fun _ => 0) ∧ (motion 0 1 0 4 law fun t => t ^ 2) ∧
      ∀ k, 0 < k → ∀ x, IsPolygon 0 1 0 law k x → ∀ t ∈ Icc (0 : ℝ) 1, x t = 0) := by
  refine ⟨fun k hk => ⟨_, euler_isPolygon hh hk⟩, fun X hX => ?_,
    ⟨fun a h r M p F hh hr size cf bd fall => ?_, ⟨drain_continuous, fun t _ _ => drain_falls t⟩,
      fun p r h0 => drain_no_bound h0, drain_bound, by simpa using emptying_motion, fun y hy => ?_,
      fun X hX => ?_⟩, law_fits, law_solutions.1, law_solutions.2, fun k hk x => law_polygon hk⟩
  · have A := polygons_are_attempts hh size (speed_nonneg hh hr bd) cf bd hX
    -- Step 2: the theorem on attempts
    obtain ⟨ha, hb, hc⟩ := (Attempts.attempts hh cf).1 X _ A
    obtain ⟨φ, hφ, x, hx⟩ := ha
    have mx := hb φ hφ x hx
    refine ⟨⟨A.maps, _, A⟩, ⟨⟨φ, hφ, x, mx, hx⟩, hb⟩, fun L hL => ?_⟩
    have uniq := fun y (hy : motion a (a + h) p r F y) => unique hL mx hy
    exact ⟨x, mx, uniq, hc x mx uniq⟩
  · -- Step 3: a solution is a limit of polygons, and there is no other
    have hM := speed_nonneg hh hr bd
    have A := polygons_are_attempts hh size hM cf bd fun k => euler_isPolygon hh k.succ_pos
    obtain ⟨⟨φ, hφ, x, hx⟩, hb, -⟩ := (Attempts.attempts hh cf).1 _ _ A
    have mx := hb φ hφ x hx
    have uniq := fun y (hy : motion a (a + h) p r F y) => falling_unique fall mx hy
    exact ⟨x, mx, uniq, fun X hX =>
      ((Attempts.attempts hh cf).1 X _ (polygons_are_attempts hh size hM cf bd hX)).2.2 x mx uniq⟩
  · have := falling_unique (fun t _ _ _ _ _ => drain_falls t) emptying_motion (by simpa using hy)
    simpa using this
  · have A := polygons_are_attempts two_pos (by norm_num : (10 : ℝ) * 2 ≤ 20) (by norm_num)
      drain_continuous.continuousOn (fun t _ => drain_bound t) hX
    have := ((Attempts.attempts two_pos drain_continuous.continuousOn).1 X _ A).2.2 _ emptying_motion
      fun y hy => falling_unique (fun t _ _ _ _ _ => drain_falls t) emptying_motion hy
    simpa using this

end Arche.Lessons.Next.N4Mapping.Polygons
