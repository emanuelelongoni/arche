import Mathlib.Logic.Function.Conjugate
import Mathlib.Data.Set.Function
import Arche.Lessons.Next.N14Orbits.TailAndCycle

/-! What a map of systems keeps (`top.orbits.what-maps-keep`). -/

namespace Arche.Lessons.Next.N14Orbits.WhatMapsKeep

open Function Arche.Lessons.Next.N14Orbits.Shared
open Arche.Lessons.Next.N14Orbits.TailAndCycle (EventuallyPeriodic exists_tailCycle
  eventuallyPeriodic_iff)

variable {X Y : Type*} {T : X → X} {S : Y → Y} {h : X → Y}

/-- Step 1. Moments go to moments. -/
theorem step1 (hs : Semiconj h T S) (n : ℕ) (x : X) : h (T^[n] x) = S^[n] (h x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; exact hs _

/-- Part (a): the orbit goes onto the orbit. -/
theorem image_orbit (hs : Semiconj h T S) (x : X) :
    h '' (Set.range fun n => T^[n] x) = Set.range fun n => S^[n] (h x) := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun n => step1 hs n x)

/-- Step 2. Repetitions go to repetitions. -/
theorem step2 (hs : Semiconj h T S) {x : X} {t p : ℕ} (hx : TailCycle T x t p) :
    ∃ t' p', TailCycle S (h x) t' p' ∧ t' ≤ t ∧ p' ∣ p := by
  have hp := hx.1
  have hlt : t < t + p := by omega
  have h1 : T^[t] x = T^[t + p] x := (hx.2 _ _ hlt).2 ⟨le_rfl, by simp⟩
  have h2 : S^[t] (h x) = S^[t + p] (h x) := by rw [← step1 hs, ← step1 hs, h1]
  obtain ⟨t', p', h'⟩ := exists_tailCycle ⟨t, t + p, hlt, h2⟩
  have h3 := (h'.2 _ _ hlt).1 h2
  exact ⟨t', p', h', h3.1, by simpa using h3.2⟩

/-- Step 3. An injective map keeps the pairs of times that show the same point. -/
theorem step3 (hs : Semiconj h T S) (hi : Injective h) (x : X) (i j : ℕ) :
    S^[i] (h x) = S^[j] (h x) ↔ T^[i] x = T^[j] x := by
  rw [← step1 hs, ← step1 hs, hi.eq_iff]

/-- These pairs determine both lengths. -/
theorem same_lengths (hs : Semiconj h T S) (hi : Injective h) (x : X) (t p : ℕ) :
    TailCycle S (h x) t p ↔ TailCycle T x t p := by
  simp only [TailCycle, step3 hs hi x]

/-- A conjugacy restricts to a bijection between the points that are back after `n` steps. -/
theorem returns_bijOn (hs : Semiconj h T S) (hb : Bijective h) (n : ℕ) :
    Set.BijOn h {x | T^[n] x = x} {y | S^[n] y = y} := by
  have key : ∀ x, S^[n] (h x) = h x ↔ T^[n] x = x := fun x => step3 hs hb.1 x n 0
  refine ⟨fun x hx => (key x).2 hx, hb.1.injOn, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hb.2 y
  exact ⟨x, (key x).1 hy, rfl⟩

/-- `top.orbits.what-maps-keep.proof`. A map of systems `h` (a) sends the orbit of `x` onto the
orbit of `h(x)`; (b) sends a point with the lengths `t` and `p` to a point with a tail `t' ≤ t` and
a cycle `p' ∣ p`; (c) if it is injective, it keeps and reflects "eventually periodic" with both
lengths, and a conjugacy gives for each `n ≥ 1` a bijection of the points back after `n` steps. -/
theorem what_maps_keep (hs : Semiconj h T S) :
    (∀ x, h '' (Set.range fun n => T^[n] x) = Set.range fun n => S^[n] (h x)) ∧
    (∀ x t p, TailCycle T x t p → EventuallyPeriodic S (h x) ∧
      ∃ t' p', TailCycle S (h x) t' p' ∧ t' ≤ t ∧ p' ∣ p) ∧
    (Injective h → ∀ x, (EventuallyPeriodic T x ↔ EventuallyPeriodic S (h x)) ∧
      ∀ t p, TailCycle T x t p ↔ TailCycle S (h x) t p) ∧
    (Bijective h → ∀ n, 1 ≤ n → Set.BijOn h {x | T^[n] x = x} {y | S^[n] y = y}) := by
  refine ⟨image_orbit hs, fun x t p hx => ?_, fun hi x => ⟨?_, fun t p =>
    (same_lengths hs hi x t p).symm⟩, fun hb n _ => returns_bijOn hs hb n⟩
  · obtain ⟨t', p', h', h1⟩ := step2 hs hx
    exact ⟨eventuallyPeriodic_iff.2 ⟨t', p', h'⟩, t', p', h', h1⟩
  · simp only [eventuallyPeriodic_iff, same_lengths hs hi x]

end Arche.Lessons.Next.N14Orbits.WhatMapsKeep
