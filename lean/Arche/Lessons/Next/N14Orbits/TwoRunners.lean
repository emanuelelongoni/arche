import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.TailAndCycle

/-! Two runners on an unknown track (`x.top.orbits.two-runners`). -/

namespace Arche.Lessons.Next.N14Orbits.TwoRunners

open Arche.Lessons.Next.N14Orbits.Shared Arche.Lessons.Next.N14Orbits.TailAndCycle

variable {X : Type*} {T : X → X} {x : X} {t p : ℕ}

/-- Step 1: the runners meet at the time `n ≥ 1` exactly if `n ≥ t` and `p ∣ n`. -/
theorem step1 (h : TailCycle T x t p) {n : ℕ} (hn : 1 ≤ n) :
    T^[n] x = T^[2 * n] x ↔ t ≤ n ∧ p ∣ n := by
  have := h.2 n (2 * n) (by omega)
  rwa [show 2 * n - n = n by omega] at this

/-- Step 1 and the last remark: there is a meeting, at the latest at the time `t + p`. -/
theorem exists_meeting (h : TailCycle T x t p) :
    ∃ n, 1 ≤ n ∧ n ≤ t + p ∧ T^[n] x = T^[2 * n] x := by
  have hp := h.1
  by_cases h0 : t = 0
  · exact ⟨p, hp, by omega, (step1 h hp).2 ⟨by omega, dvd_rfl⟩⟩
  · have hd := Nat.mod_add_div (t + p - 1) p
    have hr : (t + p - 1) % p < p := Nat.mod_lt _ hp
    have h1 : 1 ≤ p * ((t + p - 1) / p) := by omega
    exact ⟨p * ((t + p - 1) / p), h1, by omega, (step1 h h1).2 ⟨by omega, dvd_mul_right _ _⟩⟩

/-- Step 2: after the second start both stand on the same point after `k` steps exactly if
`k ≥ t`. -/
theorem step2 (h : TailCycle T x t p) {n : ℕ} (hn : 1 ≤ n) (hmeet : T^[n] x = T^[2 * n] x)
    (k : ℕ) : T^[k] x = T^[k] (T^[2 * n] x) ↔ t ≤ k := by
  rw [← hmeet, ← Function.iterate_add_apply, Nat.add_comm k n, h.2 k (n + k) (by omega),
    show n + k - k = n by omega]
  exact and_iff_left ((step1 h hn).1 hmeet).2

/-- Step 3: from a meeting point, `k ≥ 1` steps lead back exactly if `p ∣ k`. -/
theorem step3 (h : TailCycle T x t p) {n : ℕ} (hn : 1 ≤ n) (hmeet : T^[n] x = T^[2 * n] x)
    {k : ℕ} (hk : 1 ≤ k) : T^[k] (T^[n] x) = T^[n] x ↔ p ∣ k := by
  rw [← Function.iterate_add_apply, Nat.add_comm k n, eq_comm, h.2 n (n + k) (by omega),
    show n + k - n = k by omega]
  exact and_iff_right ((step1 h hn).1 hmeet).1

/-- `x.top.orbits.two-runners.solution`. Let `x` have a tail of length `t` and a cycle of length
`p`. (a) The runners meet at the time `n ≥ 1` exactly if `n ≥ t` and `p ∣ n`, and such a time
exists. For a meeting time `n`: (b) with the first runner back at `x` and the second at the
meeting point `T^[2 * n] x`, both stand on one point after `k` single steps exactly if `k ≥ t`,
so `t` is the first such `k`; (c) the least number of steps, at least one, after which the meeting
point returns is `p`. On a set with `N` points there is a meeting at the latest at the time `N`. -/
theorem two_runners (T : X → X) (x : X) (t p : ℕ) (h : TailCycle T x t p) :
    (∀ n, 1 ≤ n → (T^[n] x = T^[2 * n] x ↔ t ≤ n ∧ p ∣ n)) ∧
    (∃ n, 1 ≤ n ∧ T^[n] x = T^[2 * n] x) ∧
    (∀ n, 1 ≤ n → T^[n] x = T^[2 * n] x →
      (∀ k, T^[k] x = T^[k] (T^[2 * n] x) ↔ t ≤ k) ∧
      IsLeast {k | T^[k] x = T^[k] (T^[2 * n] x)} t ∧
      IsLeast {k | 1 ≤ k ∧ T^[k] (T^[n] x) = T^[n] x} p) ∧
    (Finite X → ∃ n, 1 ≤ n ∧ n ≤ Nat.card X ∧ T^[n] x = T^[2 * n] x) := by
  refine ⟨fun n hn => step1 h hn, ?_, fun n hn hm => ⟨step2 h hn hm, ?_, ?_⟩, fun _ => ?_⟩
  · obtain ⟨n, h1, -, h2⟩ := exists_meeting h
    exact ⟨n, h1, h2⟩
  · exact ⟨(step2 h hn hm t).2 le_rfl, fun k hk => (step2 h hn hm k).1 hk⟩
  · exact ⟨⟨h.1, (step3 h hn hm h.1).2 dvd_rfl⟩,
      fun k ⟨hk, e⟩ => Nat.le_of_dvd hk ((step3 h hn hm hk).1 e)⟩
  · obtain ⟨n, h1, h2, h3⟩ := exists_meeting h
    obtain ⟨t', p', h', hle⟩ := (tail_and_cycle T).2.2.2 inferInstance x
    obtain ⟨rfl, rfl⟩ := tailCycle_unique h h'
    exact ⟨n, h1, h2.trans hle, h3⟩

end Arche.Lessons.Next.N14Orbits.TwoRunners
