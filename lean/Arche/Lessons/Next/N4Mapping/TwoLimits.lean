import Arche.Lessons.Next.N4Mapping.Attempts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The law `x' = 3 |x| ^ (2/3)`: attempts that jump between two solutions, all solutions that start at
`0`, and the values that they reach.
-/

namespace Arche.Lessons.Next.N4Mapping.TwoLimits
open Set Filter Topology
open Arche.Lessons.Contractions.Picard (motion)
open Attempts (IsAttempts)

/-- The law `F(x) = 3 |x| ^ (2/3)`; it does not depend on the time. -/
noncomputable def F (z : ℝ × ℝ) : ℝ := 3 * |z.2| ^ (2 / 3 : ℝ)

/-- The attempts: `(t + 1/k) ^ 3` for even `k`, and `0` for odd `k`. -/
noncomputable def attempt (k : ℕ) (t : ℝ) : ℝ := if Even k then (t + 1 / k) ^ 3 else 0

/-- The errors: `1 / k ^ 3` for even `k`, and `0` for odd `k`. -/
noncomputable def error (k : ℕ) : ℝ := if Even k then 1 / (k : ℝ) ^ 3 else 0

theorem F_continuous : Continuous F :=
  continuous_const.mul (continuous_snd.abs.rpow_const fun _ => .inr (by norm_num))

theorem F_cube (t : ℝ) {u : ℝ} (hu : 0 ≤ u) : F (t, u ^ 3) = 3 * u ^ 2 := by
  have : (u ^ 3) ^ (2 / 3 : ℝ) = u ^ 2 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu, ← Real.rpow_natCast u 2]
    norm_num
  rw [F, abs_of_nonneg (pow_nonneg hu 3), this]

theorem F_zero (t : ℝ) : F (t, 0) = 0 := by simpa using F_cube t le_rfl

/-- `((t + c) ^ 3)' = 3 (t + c) ^ 2 = F((t + c) ^ 3)`. -/
theorem cube_solves {t c : ℝ} (h : 0 ≤ t + c) :
    HasDerivAt (fun t => (t + c) ^ 3) (F (t, (t + c) ^ 3)) t := by
  rw [F_cube t h]
  simpa using ((hasDerivAt_id t).add_const c).fun_pow 3

/-- For even `k` the attempt satisfies the law exactly. -/
theorem attempt_even {k : ℕ} (hk : Even k) :
    attempt k 0 = 1 / (k : ℝ) ^ 3 ∧
      ∀ t, 0 ≤ t → HasDerivAt (attempt k) (F (t, attempt k t)) t := by
  have e : attempt k = fun t => (t + 1 / (k : ℝ)) ^ 3 := by funext t; rw [attempt, ite_eq_left hk]
  rw [e]
  exact ⟨by simp, fun t ht => cube_solves (by positivity)⟩

theorem attempt_odd {k : ℕ} (hk : ¬ Even k) : attempt k = fun _ => 0 := by
  funext t; rw [attempt, ite_eq_right hk]

theorem attempt_continuous (k : ℕ) : Continuous (attempt k) := by
  unfold attempt; split_ifs <;> fun_prop

/-- The difference in the integral equation is exactly the error. -/
theorem attempt_error (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    attempt k t - ∫ s in (0 : ℝ)..t, F (s, attempt k s) = error k := by
  by_cases hk : Even k
  · obtain ⟨h0, hd⟩ := attempt_even hk
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := attempt k)
      (fun s hs => hd s (by rw [uIcc_of_le ht] at hs; exact hs.1))
      ((F_continuous.comp (continuous_id.prodMk (attempt_continuous k))).intervalIntegrable 0 t),
      h0, error, ite_eq_left hk]
    ring
  · simp [attempt_odd hk, F_zero, error, hk]

theorem error_small : Tendsto (fun k => error (k + 1)) atTop (𝓝 0) := by
  have lim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun k => ?_) (fun k => ?_) lim
  · unfold error; split_ifs <;> positivity
  · unfold error
    split_ifs
    · push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact le_self_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by norm_num)
    · positivity

/-- All values of the attempts lie in `[-8, 8]`. -/
theorem attempt_maps {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ attempt k t ∧ attempt k t ≤ 8 := by
  unfold attempt
  split_ifs
  · have h : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk
    have h' : 0 ≤ t + 1 / (k : ℝ) := by positivity
    refine ⟨by positivity, ?_⟩
    calc (t + 1 / (k : ℝ)) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h' (by linarith) 3
      _ = 8 := by norm_num
  · norm_num

/-- The hypotheses of the theorem on attempts hold; the attempts are numbered from `k = 1`. -/
theorem isAttempts :
    IsAttempts 0 1 (0 : ℝ) 8 F (fun k => attempt (k + 1)) (fun k => error (k + 1)) where
  cont _ := (attempt_continuous _).continuousOn
  maps k t ht := by
    rw [zero_add] at ht
    have := attempt_maps (k := k + 1) (by omega) ht.1 ht.2
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg this.1]
    exact this.2
  small := error_small
  error k t ht := by
    rw [sub_zero, attempt_error _ ht.1, Real.norm_of_nonneg]
    unfold error; split_ifs <;> positivity

/-- The attempts with even numbers converge uniformly to `t ^ 3`. -/
theorem even_limit :
    TendstoUniformlyOn (fun k => attempt (2 * (k + 1))) (fun t => t ^ 3) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have lim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [lim.eventually_lt_const (show 0 < ε / 7 by positivity)] with k hk t ht
  set c : ℝ := 1 / ((2 * (k + 1) : ℕ) : ℝ) with hc
  have c0 : 0 ≤ c := by positivity
  have ck : c ≤ 1 / ((k : ℝ) + 1) := by
    rw [hc]; push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have c1 : c ≤ 1 := ck.trans (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have e : attempt (2 * (k + 1)) t = (t + c) ^ 3 := by rw [attempt, ite_eq_left (even_two_mul _)]
  rw [e, dist_comm, Real.dist_eq, show (t + c) ^ 3 - t ^ 3 = c * (3 * t ^ 2 + 3 * t * c + c ^ 2) by ring,
    abs_of_nonneg (mul_nonneg c0 (by have := ht.1; positivity))]
  have : 3 * t ^ 2 + 3 * t * c + c ^ 2 ≤ 7 := by nlinarith [ht.1, ht.2]
  nlinarith

/-- The attempts with odd numbers converge uniformly to `0`. -/
theorem odd_limit :
    TendstoUniformlyOn (fun k => attempt (2 * k + 1)) (fun _ => 0) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Eventually.of_forall fun k t _ => ?_
  rw [attempt_odd (by simp), dist_self]
  exact hε

/-- The whole sequence does not converge, not even at the time `1`. -/
theorem no_limit (v : ℝ) : ¬ Tendsto (fun k => attempt (k + 1) 1) atTop (𝓝 v) := by
  intro h
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have a := h.comp (tendsto_atTop_mono (fun k => (by simp only [id]; omega : id k ≤ 2 * k + 1)) tendsto_id)
  have b := h.comp (tendsto_atTop_mono (fun k => (by simp only [id]; omega : id k ≤ 2 * k)) tendsto_id)
  have ev := tendsto_nhds_unique a (even_limit.tendsto_at one)
  have od := tendsto_nhds_unique b (odd_limit.tendsto_at one)
  rw [ev] at od
  norm_num at od

/-- The solution that waits until the time `c`. -/
noncomputable def waiting (c t : ℝ) : ℝ := if t ≤ c then 0 else (t - c) ^ 3

theorem waiting_late {c t : ℝ} (h : c ≤ t) : waiting c t = (t - c) ^ 3 := by
  unfold waiting
  split_ifs with h'
  · rw [le_antisymm h' h]; ring
  · rfl

theorem waiting_solves (c t : ℝ) : HasDerivAt (waiting c) (F (t, waiting c t)) t := by
  have early : ∀ s ≤ c, waiting c s = 0 := fun s hs => ite_eq_left hs
  rcases lt_trichotomy t c with h | rfl | h
  · rw [early t h.le, F_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs using early s (le_of_lt hs)
  · -- both one-sided derivatives are `0`
    rw [early t le_rfl, F_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun s hs => early s hs) (early t le_rfl)
    · have d : HasDerivAt (fun s => (s - t) ^ 3) 0 t := by
        simpa using ((hasDerivAt_id t).sub_const t).fun_pow 3
      exact d.hasDerivWithinAt.congr (fun s hs => waiting_late hs) (waiting_late le_rfl)
  · have d := cube_solves (t := t) (c := -c) (by linarith)
    rw [waiting_late h.le]
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs using waiting_late (le_of_lt hs)

/-- Each `waiting c` with `0 ≤ c` is a solution with values in `[-8, 8]`. -/
theorem waiting_motion {c : ℝ} (h0 : 0 ≤ c) : motion 0 1 (0 : ℝ) 8 F (waiting c) := by
  refine ⟨fun t ht => ?_, ite_eq_left h0, fun t _ => (waiting_solves c t).hasDerivWithinAt⟩
  rw [mem_closedBall_zero_iff]
  unfold waiting
  split_ifs with h
  · norm_num
  · have h : 0 ≤ t - c := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc (t - c) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ h (by linarith [ht.2]) 3
      _ ≤ 8 := by norm_num

/-- There are no other solutions. -/
theorem only_waiting {x : ℝ → ℝ} (hx : motion 0 1 (0 : ℝ) 8 F x) :
    ∃ c ∈ Icc (0 : ℝ) 1, EqOn x (waiting c) (Icc 0 1) := by
  obtain ⟨-, start, law⟩ := hx
  have cont : ContinuousOn x (Icc 0 1) := fun t ht => (law t ht).continuousWithinAt
  have inner : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (F (t, x t)) t := fun t ht =>
    (law t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  -- `x' ≥ 0`, so `x` does not decrease, and `x ≥ 0`
  have mono : MonotoneOn x (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) cont ?_ ?_ <;> rw [interior_Icc]
    · exact fun t ht => (inner t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(inner t ht).deriv, F]
      positivity
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t := fun t ht => start ▸ mono zero ht ht.1
  -- the greatest `c` with `x c = 0`
  obtain ⟨c, ⟨hc, xc⟩, greatest⟩ : ∃ c, IsGreatest {t ∈ Icc (0 : ℝ) 1 | x t = 0} c := by
    refine IsCompact.exists_isGreatest ?_ ⟨0, zero, start⟩
    exact isCompact_Icc.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := 0)))
      fun t ht => ht.1
  refine ⟨c, hc, fun t ht => ?_⟩
  rcases le_or_gt t c with h | h
  · rw [waiting, ite_eq_left h]
    exact le_antisymm (xc ▸ mono ht hc h) (nonneg t ht)
  · rw [waiting_late h.le]
    have pos : ∀ s ∈ Ioc c t, 0 < x s := fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans hs.1.le, hs.2.trans ht.2⟩
      exact lt_of_le_of_ne (nonneg s hs') fun e => hs.1.not_ge (greatest ⟨hs', e.symm⟩)
    -- the function `x ^ (1/3)` has the derivative `1` on `(c, t)`
    have root : ∀ s ∈ Ioo c t, HasDerivAt (fun s => x s ^ (1 / 3 : ℝ)) 1 s := by
      intro s hs
      have p := pos s ⟨hs.1, hs.2.le⟩
      have d := (inner s ⟨hc.1.trans_lt hs.1, hs.2.trans_le ht.2⟩).rpow_const (p := 1 / 3)
        (.inl p.ne')
      have e : F (s, x s) * (1 / 3) * x s ^ (1 / 3 - 1 : ℝ) = 1 := by
        rw [F, abs_of_pos p]
        have : x s ^ (2 / 3 : ℝ) * x s ^ (1 / 3 - 1 : ℝ) = 1 := by
          rw [← Real.rpow_add p]; norm_num
        linear_combination this
      rwa [e] at d
    have croot : ContinuousOn (fun s => x s ^ (1 / 3 : ℝ)) (Icc c t) :=
      (cont.mono (Icc_subset_Icc hc.1 ht.2)).rpow_const fun _ _ => .inr (by norm_num)
    obtain ⟨_, _, slope⟩ := exists_hasDerivAt_eq_slope _ _ h croot root
    simp only [xc] at slope
    rw [Real.zero_rpow (by norm_num), sub_zero, eq_div_iff (by linarith), one_mul] at slope
    rw [slope, ← Real.rpow_natCast, ← Real.rpow_mul (nonneg t ht)]
    norm_num

/-- The values at the time `1` fill the interval `[0, 1]`. -/
theorem reached : {v | ∃ x, motion 0 1 (0 : ℝ) 8 F x ∧ x 1 = v} = Icc 0 1 := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, h⟩ := only_waiting hx
    rw [h one, waiting_late hc.2]
    have : 0 ≤ 1 - c := by linarith [hc.2]
    exact ⟨by positivity, pow_le_one₀ this (by linarith [hc.1])⟩
  · intro hv
    have r0 := Real.rpow_nonneg hv.1 (1 / 3 : ℝ)
    have r1 := Real.rpow_le_one hv.1 hv.2 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    refine ⟨waiting (1 - v ^ (1 / 3 : ℝ)), waiting_motion (by linarith), ?_⟩
    rw [waiting_late (by linarith), sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hv.1]
    norm_num

/-- Certifies `top.mapping.eg-two-limits`. -/
theorem two_limits :
    -- the attempts
    (∀ k, Even k → attempt k 0 = 1 / (k : ℝ) ^ 3 ∧
      ∀ t, 0 ≤ t → HasDerivAt (attempt k) (F (t, attempt k t)) t) ∧
    (∀ k t, 0 ≤ t → attempt k t - ∫ s in (0 : ℝ)..t, F (s, attempt k s) = error k) ∧
    IsAttempts 0 1 (0 : ℝ) 8 F (fun k => attempt (k + 1)) (fun k => error (k + 1)) ∧
    (attempt 10 1 = 1.331 ∧ attempt 11 1 = 0 ∧ |attempt 12 1 - 1.27| < 0.005) ∧
    TendstoUniformlyOn (fun k => attempt (2 * (k + 1))) (fun t => t ^ 3) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun k => attempt (2 * k + 1)) (fun _ => 0) atTop (Icc 0 1) ∧
    (motion 0 1 (0 : ℝ) 8 F (fun t => t ^ 3) ∧ motion 0 1 (0 : ℝ) 8 F (fun _ => 0)) ∧
    (¬ ∃ x, TendstoUniformlyOn (fun k => attempt (k + 1)) x atTop (Icc 0 1)) ∧
    -- all solutions
    (∀ x, motion 0 1 (0 : ℝ) 8 F x ↔ ∃ c ∈ Icc (0 : ℝ) 1, EqOn x (waiting c) (Icc 0 1)) ∧
    -- what can be reached
    (∀ c ∈ Icc (0 : ℝ) 1, waiting c 1 = (1 - c) ^ 3) ∧
    {v | ∃ x, motion 0 1 (0 : ℝ) 8 F x ∧ x 1 = v} = Icc 0 1 ∧
    IsCompact {v | ∃ x, motion 0 1 (0 : ℝ) 8 F x ∧ x 1 = v} := by
  have copy : ∀ {x y : ℝ → ℝ}, motion 0 1 (0 : ℝ) 8 F y → EqOn x y (Icc 0 1) →
      motion 0 1 (0 : ℝ) 8 F x := by
    intro x y hy e
    refine ⟨fun t ht => e ht ▸ hy.1 ht, (e ⟨le_rfl, zero_le_one⟩).trans hy.2.1, fun t ht => ?_⟩
    rw [e ht]
    exact (hy.2.2 t ht).congr e (e ht)
  refine ⟨fun k => attempt_even, fun k t => attempt_error k, isAttempts, ⟨?_, ?_, ?_⟩, even_limit,
    odd_limit, ⟨?_, ?_⟩, fun ⟨x, hx⟩ => no_limit _ (hx.tendsto_at ⟨zero_le_one, le_rfl⟩),
    fun x => ⟨only_waiting, fun ⟨c, hc, e⟩ => copy (waiting_motion hc.1) e⟩,
    fun c hc => waiting_late hc.2, reached, reached ▸ isCompact_Icc⟩
  · rw [attempt, ite_eq_left (by decide)]; norm_num
  · rw [attempt, ite_eq_right (by decide)]
  · rw [attempt, ite_eq_left (by decide), abs_lt]; constructor <;> norm_num
  · refine copy (waiting_motion le_rfl) fun t ht => ?_
    simp [waiting_late ht.1]
  · refine copy (waiting_motion zero_le_one) fun t ht => ?_
    rw [waiting, ite_eq_left ht.2]

end Arche.Lessons.Next.N4Mapping.TwoLimits
