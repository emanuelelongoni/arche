import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.Shared

/-! A tail and a cycle: the shape of one orbit (`top.orbits.tail-and-cycle`). -/

namespace Arche.Lessons.Next.N14Orbits.TailAndCycle

open Arche.Lessons.Next.N14Orbits.Shared

variable {X : Type*} {T : X → X} {x : X}

/-- The point `y` returns to itself after some positive number of steps. -/
def Periodic (T : X → X) (y : X) : Prop := ∃ n ≥ 1, T^[n] y = y

/-- Some point of the orbit of `y` is periodic. -/
def EventuallyPeriodic (T : X → X) (y : X) : Prop := ∃ i, Periodic T (T^[i] y)

/-- Step 1: two times that show the same point agree for ever after. -/
theorem step1 {i j : ℕ} (h : T^[i] x = T^[j] x) (k : ℕ) : T^[i + k] x = T^[j + k] x := by
  rw [Nat.add_comm i, Nat.add_comm j, Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- The repetition in Step 2: one period may be added `k` times. -/
theorem add_periods {t p : ℕ} (h : T^[t] x = T^[t + p] x) {i : ℕ} (hi : t ≤ i) (k : ℕ) :
    T^[i] x = T^[i + k * p] x := by
  have one : ∀ m, t ≤ m → T^[m] x = T^[m + p] x := by
    intro m hm
    have := step1 h (m - t)
    rwa [show t + (m - t) = m by omega, show t + p + (m - t) = m + p by omega] at this
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, one (i + k * p) (by omega)]
    congr 1
    ring_nf

/-- Steps 2 and 3: if two times show the same point, the least time `t` that is repeated and the
least return time `p` from there describe all coincidences. -/
theorem exists_tailCycle (h : ∃ i j, i < j ∧ T^[i] x = T^[j] x) : ∃ t p, TailCycle T x t p := by
  classical
  -- Step 2: the choice of `t` and `p`
  let t := Nat.find h
  have ht : ∃ j, t < j ∧ T^[t] x = T^[j] x := Nat.find_spec h
  have ht_min : ∀ i j, i < j → T^[i] x = T^[j] x → t ≤ i := fun i j hij e =>
    Nat.find_min' h ⟨j, hij, e⟩
  have hex : ∃ p, 1 ≤ p ∧ T^[t] x = T^[t + p] x := by
    obtain ⟨j, hj, e⟩ := ht
    exact ⟨j - t, by omega, by rwa [show t + (j - t) = j by omega]⟩
  let p := Nat.find hex
  obtain ⟨hp, hret⟩ : 1 ≤ p ∧ T^[t] x = T^[t + p] x := Nat.find_spec hex
  have hp_min : ∀ r, 1 ≤ r → T^[t] x = T^[t + r] x → p ≤ r := fun r hr e =>
    Nat.find_min' hex ⟨hr, e⟩
  refine ⟨t, p, hp, fun i j hij => ⟨fun e => ?_, ?_⟩⟩
  · -- Step 3
    have hti := ht_min i j hij e
    refine ⟨hti, ?_⟩
    have hk : i ≤ t + i * p := by nlinarith
    have e1 : T^[t] x = T^[t + i * p] x := add_periods hret le_rfl i
    have e2 : T^[t + i * p] x = T^[t + i * p + (j - i)] x := by
      have := step1 e (t + i * p - i)
      rwa [show i + (t + i * p - i) = t + i * p by omega,
        show j + (t + i * p - i) = t + i * p + (j - i) by omega] at this
    have e3 : T^[t + (j - i)] x = T^[t + i * p + (j - i)] x := by
      have := add_periods hret (i := t + (j - i)) (by omega) i
      rwa [show t + (j - i) + i * p = t + i * p + (j - i) by omega] at this
    have e4 : T^[t + (j - i) % p] x = T^[t + (j - i)] x := by
      have := add_periods hret (i := t + (j - i) % p) (by omega) ((j - i) / p)
      rwa [show t + (j - i) % p + (j - i) / p * p = t + (j - i) by
        have := Nat.mod_add_div' (j - i) p; omega] at this
    have e5 : T^[t] x = T^[t + (j - i) % p] x := by rw [e4, e3, ← e2, ← e1]
    have hr : (j - i) % p < p := Nat.mod_lt _ hp
    by_contra hnd
    have : 1 ≤ (j - i) % p := by
      rcases Nat.eq_zero_or_pos ((j - i) % p) with h0 | h0
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnd
      · exact h0
    have := hp_min _ this e5
    omega
  · -- the converse is Step 2
    rintro ⟨hi, k, hk⟩
    have := add_periods hret hi k
    rwa [show i + k * p = j by rw [Nat.mul_comm]; omega] at this

/-- Step 4, the characterisation of `t`: it is the least time that is repeated later. -/
theorem tail_isLeast {t p : ℕ} (h : TailCycle T x t p) :
    IsLeast {i | ∃ j, i < j ∧ T^[i] x = T^[j] x} t := by
  have := h.1
  exact ⟨⟨t + p, by omega, (h.2 t (t + p) (by omega)).2 ⟨le_rfl, by simp⟩⟩,
    fun i ⟨j, hij, e⟩ => ((h.2 i j hij).1 e).1⟩

/-- Step 4, the characterisation of `p`: it is the least difference of two times with one point. -/
theorem cycle_isLeast {t p : ℕ} (h : TailCycle T x t p) :
    IsLeast {d | ∃ i j, i < j ∧ T^[i] x = T^[j] x ∧ d = j - i} p := by
  have := h.1
  refine ⟨⟨t, t + p, by omega, (h.2 t (t + p) (by omega)).2 ⟨le_rfl, by simp⟩, by omega⟩, ?_⟩
  rintro d ⟨i, j, hij, e, rfl⟩
  exact Nat.le_of_dvd (by omega) ((h.2 i j hij).1 e).2

/-- Step 4: the numbers `t` and `p` are determined. -/
theorem tailCycle_unique {t p t' p' : ℕ} (h : TailCycle T x t p) (h' : TailCycle T x t' p') :
    t = t' ∧ p = p' :=
  ⟨(tail_isLeast h).unique (tail_isLeast h'), (cycle_isLeast h).unique (cycle_isLeast h')⟩

/-- Step 4: the points at the times below `t + p` are different. -/
theorem injOn_iterate {t p : ℕ} (h : TailCycle T x t p) :
    Set.InjOn (fun n => T^[n] x) (Finset.range (t + p) : Set ℕ) := by
  have key : ∀ i j, i < j → j < t + p → T^[i] x ≠ T^[j] x := by
    intro i j hij hj e
    obtain ⟨hi, hd⟩ := (h.2 i j hij).1 e
    have := Nat.le_of_dvd (by omega) hd
    omega
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd e (key i j hij hj)
  · exact hij
  · exact absurd e.symm (key j i hij hi)

/-- Step 4: the points at the times below `t + p` are the whole orbit. -/
theorem orbit_eq {t p : ℕ} (h : TailCycle T x t p) :
    Set.range (fun n => T^[n] x) = (fun n => T^[n] x) '' (Finset.range (t + p) : Set ℕ) := by
  have hp := h.1
  apply Set.Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    by_cases hn : n < t + p
    · exact ⟨n, by simpa using hn, rfl⟩
    · have hr : (n - t) % p < p := Nat.mod_lt _ hp
      have hd := Nat.mod_add_div (n - t) p
      have hle := Nat.mod_le (n - t) p
      refine ⟨t + (n - t) % p, by simpa using hr, ?_⟩
      refine (h.2 _ n (by omega)).2 ⟨by omega, (n - t) / p, by omega⟩
  · rintro _ ⟨n, -, rfl⟩
    exact ⟨n, rfl⟩

/-- Step 4: the orbit has exactly `t + p` points. -/
theorem orbit_ncard {t p : ℕ} (h : TailCycle T x t p) :
    (Set.range fun n => T^[n] x).Finite ∧ (Set.range fun n => T^[n] x).ncard = t + p := by
  rw [orbit_eq h]
  refine ⟨(Finset.finite_toSet _).image _, ?_⟩
  rw [(injOn_iterate h).ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- The point is eventually periodic exactly if two times show the same point (Step 5). -/
theorem eventuallyPeriodic_iff_repeat :
    EventuallyPeriodic T x ↔ ∃ i j, i < j ∧ T^[i] x = T^[j] x := by
  constructor
  · rintro ⟨i, n, hn, e⟩
    refine ⟨i, n + i, by omega, ?_⟩
    rw [Function.iterate_add_apply, e]
  · rintro ⟨i, j, hij, e⟩
    refine ⟨i, j - i, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show j - i + i = j by omega, e]

/-- Step 5: `x` is eventually periodic exactly in case (b). -/
theorem eventuallyPeriodic_iff : EventuallyPeriodic T x ↔ ∃ t p, TailCycle T x t p := by
  rw [eventuallyPeriodic_iff_repeat]
  exact ⟨exists_tailCycle, fun ⟨t, p, h⟩ => by
    obtain ⟨j, hj, e⟩ := (tail_isLeast h).1
    exact ⟨t, j, hj, e⟩⟩

/-- Step 5: `n ≥ 1` steps lead back to `x` exactly if there is no tail and `p ∣ n`. -/
theorem return_iff {t p : ℕ} (h : TailCycle T x t p) {n : ℕ} (hn : 1 ≤ n) :
    T^[n] x = x ↔ t = 0 ∧ p ∣ n := by
  have := h.2 0 n (by omega)
  simp only [Function.iterate_zero, id_eq, Nat.le_zero, Nat.sub_zero] at this
  rw [← this, eq_comm]

/-- Step 5: `x` is periodic exactly if `t = 0`. -/
theorem periodic_iff {t p : ℕ} (h : TailCycle T x t p) : Periodic T x ↔ t = 0 :=
  ⟨fun ⟨_, hn, e⟩ => ((return_iff h hn).1 e).1,
    fun h0 => ⟨p, h.1, (return_iff h h.1).2 ⟨h0, dvd_rfl⟩⟩⟩

/-- Step 5: for `t = 0` the number `p` is the least period. -/
theorem least_period {p : ℕ} (h : TailCycle T x 0 p) : IsLeast {n | 1 ≤ n ∧ T^[n] x = x} p :=
  ⟨⟨h.1, (return_iff h h.1).2 ⟨rfl, dvd_rfl⟩⟩,
    fun _ ⟨hn, e⟩ => Nat.le_of_dvd hn ((return_iff h hn).1 e).2⟩

/-- Step 6: in a finite set two of the first `N + 1` points are equal, so case (b) holds, and
`t + p ≤ N`. -/
theorem finite_case [Finite X] (T : X → X) (x : X) :
    ∃ t p, TailCycle T x t p ∧ t + p ≤ Nat.card X := by
  have hrep : ∃ i j, i < j ∧ T^[i] x = T^[j] x := by
    have := Fintype.ofFinite X
    obtain ⟨a, b, hab, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun n : Fin (Fintype.card X + 1) => T^[n.1] x) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact ⟨a, b, h, e⟩
    · exact ⟨b, a, h, e.symm⟩
  obtain ⟨t, p, h⟩ := exists_tailCycle hrep
  refine ⟨t, p, h, ?_⟩
  rw [← (orbit_ncard h).2, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- `top.orbits.tail-and-cycle.proof`. For a map `T` of a set and a point `x`:
exactly one of (a) "all points of the orbit are different" and (b) "there are `t`, `p` with
`TailCycle T x t p`" is true; in case (b) `t` and `p` are determined, the orbit has exactly `t + p`
points, `x` is periodic exactly if `t = 0`, and then `p` is the least period; `x` is eventually
periodic exactly in case (b); and if `X` is finite, (b) holds for every point, with
`t + p ≤ N`. -/
theorem tail_and_cycle (T : X → X) :
    (∀ x : X, ((Function.Injective fun n : ℕ => T^[n] x) ∨ ∃ t p, TailCycle T x t p) ∧
      ¬ ((Function.Injective fun n : ℕ => T^[n] x) ∧ ∃ t p, TailCycle T x t p)) ∧
    (∀ (x : X) (t p : ℕ), TailCycle T x t p →
      (∀ t' p', TailCycle T x t' p' → t' = t ∧ p' = p) ∧
      ((Set.range fun n => T^[n] x).Finite ∧ (Set.range fun n => T^[n] x).ncard = t + p) ∧
      (Periodic T x ↔ t = 0) ∧
      (t = 0 → IsLeast {n | 1 ≤ n ∧ T^[n] x = x} p)) ∧
    (∀ x : X, EventuallyPeriodic T x ↔ ∃ t p, TailCycle T x t p) ∧
    (Finite X → ∀ x : X, ∃ t p, TailCycle T x t p ∧ t + p ≤ Nat.card X) := by
  refine ⟨fun x => ?_, fun x t p h => ⟨fun t' p' h' => tailCycle_unique h' h, orbit_ncard h,
    periodic_iff h, ?_⟩, fun x => eventuallyPeriodic_iff, fun _ x => finite_case T x⟩
  · constructor
    · by_cases hinj : Function.Injective fun n : ℕ => T^[n] x
      · exact Or.inl hinj
      · refine Or.inr (exists_tailCycle ?_)
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨i, j, e, hne⟩ := hinj
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨i, j, h, e⟩
        · exact ⟨j, i, h, e.symm⟩
    · rintro ⟨hinj, t, p, h⟩
      obtain ⟨j, hj, e⟩ := (tail_isLeast h).1
      exact hj.ne (hinj e)
  · rintro rfl
    exact least_period h

end Arche.Lessons.Next.N14Orbits.TailAndCycle
