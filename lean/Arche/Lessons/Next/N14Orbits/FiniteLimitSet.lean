import Arche.Lessons.Next.N14Orbits.LimitSetBasics
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Set.Card

/-! A finite limit set is a cycle: late in time the orbit is near exactly one of its points. -/

namespace Arche.Lessons.Next.N14Orbits.FiniteLimitSet

open Filter Topology Function Arche.Lessons.Next.N14Orbits.Shared
open Arche.Lessons.Next.N14Orbits.LimitSetBasics

variable {X : Type*} [MetricSpace X] {T : X → X} {x : X}

/-- Step 1. The two distances. -/
theorem two_distances (hT : Continuous T) {S : Set X} (hS : S.Finite) :
    ∃ r δ : ℝ, 0 < δ ∧ δ ≤ r ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r ≤ dist p q) ∧
      ∀ q ∈ S, ∀ y, dist y q < δ → dist (T y) (T q) < r := by
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r ≤ dist p q := by
    refine (eventually_all_finite hS).2 fun p _ => (eventually_all_finite hS).2 fun q _ => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h => absurd hpq h
    · filter_upwards [Ioc_mem_nhdsGT (half_pos (dist_pos.2 hpq))] with r hr _
      linarith [hr.2]
  obtain ⟨r, hr, hr0⟩ := (hr.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ S, ∀ y, dist y q < δ → dist (T y) (T q) < r := by
    refine (eventually_all_finite hS).2 fun q _ => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hT q r hr0
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ' y hy
    exact h y (hy.trans_le hδ'.2)
  obtain ⟨δ, hδ, hδr⟩ := (hδ.and (Ioc_mem_nhdsGT hr0)).exists
  exact ⟨r, δ, hδr.1, hδr.2, hr, hδ⟩

/-- Two points of the limit set that are both nearer than `r` to one point are equal. -/
theorem eq_of_near {S : Set X} {r : ℝ} (hr : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r ≤ dist p q)
    {p q y : X} (hp : p ∈ S) (hq : q ∈ S) (h1 : dist y p < r) (h2 : dist y q < r) : p = q := by
  by_contra hne
  have := hr p hp q hq hne
  have := dist_triangle_left p q y
  linarith

omit [MetricSpace X] in
/-- A periodic point has tail `0` and a cycle of the length of its least period, which is the number
of points of its orbit. -/
theorem tailCycle_of_periodic {q : X} (hq : q ∈ periodicPts T) :
    TailCycle T q 0 (Set.range fun n => T^[n] q).ncard := by
  have hpos := minimalPeriod_pos_of_mem_periodicPts hq
  have hrange : (Set.range fun n => T^[n] q) = (fun n => T^[n] q) '' Set.Iio (minimalPeriod T q) := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n % minimalPeriod T q, Nat.mod_lt _ hpos, iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨n, _, rfl⟩
      exact ⟨n, rfl⟩
  have hcard : (Set.range fun n => T^[n] q).ncard = minimalPeriod T q := by
    rw [hrange, Set.InjOn.ncard_image iterate_injOn_Iio_minimalPeriod, Set.ncard_eq_toFinset_card']
    simp
  rw [hcard]
  refine ⟨hpos, fun i j hij => ?_⟩
  have key : T^[j] q = T^[j - i] (T^[i] q) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
  rw [← minimalPeriod_apply_iterate hq i, ← isPeriodicPt_iff_minimalPeriod_dvd, key]
  exact ⟨fun h => ⟨Nat.zero_le _, h.symm⟩, fun h => h.2.symm⟩

/-- Certifies `top.orbits.finite-limit-set.proof`. The limit set `ω` has `p = ω.ncard ≥ 1` points;
it is the orbit of each of its points `q`, and `q` has tail `0` and a cycle of length `p`; the orbit
of `x` follows the orbit of a point of `ω`; and if `ω = {q}`, then `q` is fixed and the orbit
converges to `q`. -/
theorem finite_limit_set [CompactSpace X] (hT : Continuous T) (x : X)
    (hfin : (limitSet T x).Finite) :
    1 ≤ (limitSet T x).ncard ∧
    (∀ q ∈ limitSet T x, limitSet T x = Set.range (fun n => T^[n] q) ∧
      TailCycle T q 0 (limitSet T x).ncard) ∧
    (∃ q ∈ limitSet T x, Tendsto (fun n => dist (T^[n] x) (T^[n] q)) atTop (𝓝 0)) ∧
    (∀ q, limitSet T x = {q} → T q = q ∧ Tendsto (fun n => T^[n] x) atTop (𝓝 q)) := by
  obtain ⟨-, -, hc⟩ := limit_set_basics hT x
  obtain ⟨hne, -, hnear⟩ := hc inferInstance
  -- Step 1
  obtain ⟨r, δ, hδ, hδr, hr, hcont⟩ := two_distances hT hfin
  -- Step 2: `Q k` is the point `q_{N+k}` of the prose
  obtain ⟨N, hN⟩ := hnear δ hδ
  choose Q hQω hQd using fun k => hN (N + k) (Nat.le_add_right N k)
  have hstep : ∀ k, T (Q k) = Q (k + 1) := fun k => by
    have h1 : dist (T^[N + (k + 1)] x) (T (Q k)) < r := by
      rw [← add_assoc, iterate_succ_apply']
      exact hcont _ (hQω k) _ (hQd k)
    exact eq_of_near hr (map_mem_limitSet hT (hQω k)) (hQω _) h1 ((hQd _).trans_le hδr)
  have hQ : ∀ k, T^[k] (Q 0) = Q k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih, hstep]
  -- Step 3: every point of the limit set occurs infinitely often among the `Q k`
  have hocc : ∀ q ∈ limitSet T x, ∀ M, ∃ k ≥ M, T^[k] (Q 0) = q := fun q hq M => by
    obtain ⟨n, hn, hd⟩ := hq δ hδ (N + M)
    obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
    exact ⟨k, by omega, (hQ k).trans
      (eq_of_near hr (hQω k) hq ((hQd k).trans_le hδr) (hd.trans_le hδr))⟩
  have hcycle : ∀ q ∈ limitSet T x, limitSet T x = Set.range (fun n => T^[n] q) ∧
      q ∈ periodicPts T := fun q hq => by
    obtain ⟨k, -, hk⟩ := hocc q hq 0
    have hlate : ∀ y ∈ limitSet T x, ∀ M, ∃ m ≥ M, T^[m] q = y := fun y hy M => by
      obtain ⟨j, hj, hjy⟩ := hocc y hy (M + k)
      refine ⟨j - k, by omega, ?_⟩
      rw [← hk, ← iterate_add_apply, Nat.sub_add_cancel (by omega), hjy]
    constructor
    · refine Set.Subset.antisymm (fun y hy => ?_) ?_
      · obtain ⟨m, -, hm⟩ := hlate y hy 0
        exact ⟨m, hm⟩
      · rintro _ ⟨m, rfl⟩
        show T^[m] q ∈ _
        rw [← hk, ← iterate_add_apply, hQ]
        exact hQω _
    · obtain ⟨m, hm, hmq⟩ := hlate q hq 1
      exact ⟨m, hm, hmq⟩
  -- Step 4: the right starting point
  have hfollow : ∃ q ∈ limitSet T x,
      Tendsto (fun n => dist (T^[n] x) (T^[n] q)) atTop (𝓝 0) := by
    obtain ⟨k, hk, hk0⟩ := hocc (Q 0) (hQω 0) N
    have hq : T^[N] (T^[k - N] (Q 0)) = Q 0 := by
      rw [← iterate_add_apply, Nat.add_sub_cancel' hk, hk0]
    refine ⟨T^[k - N] (Q 0), by rw [hQ]; exact hQω _, ?_⟩
    generalize T^[k - N] (Q 0) = q at hq
    have hqn : ∀ j, T^[N + j] q = Q j := fun j => by
      rw [add_comm, iterate_add_apply, hq, hQ]
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := hnear (min ε r) (lt_min hε (hδ.trans_le hδr))
    refine ⟨N + M, fun n hn => ?_⟩
    obtain ⟨q', hq', hd⟩ := hM n (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
    have : q' = Q j := eq_of_near hr hq' (hQω j) (hd.trans_le (min_le_right _ _))
      ((hQd j).trans_le hδr)
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, hqn, ← this]
    exact hd.trans_le (min_le_left _ _)
  refine ⟨(Set.ncard_pos hfin).2 hne, fun q hq => ⟨(hcycle q hq).1, ?_⟩, hfollow, fun q hq => ?_⟩
  · have := tailCycle_of_periodic (hcycle q hq).2
    rwa [← (hcycle q hq).1] at this
  · have hfix : T q = q := by
      have : T q ∈ limitSet T x := map_mem_limitSet hT (by rw [hq]; rfl)
      rwa [hq] at this
    obtain ⟨q', hq', h⟩ := hfollow
    obtain rfl : q' = q := by rwa [hq] at hq'
    refine ⟨hfix, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    simpa only [iterate_fixed hfix] using h

end Arche.Lessons.Next.N14Orbits.FiniteLimitSet
