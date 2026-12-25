import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Arche.Lessons.Next.N14Orbits.WhatMapsKeep

/-! The numbers of returns do not decide every finite system (`top.orbits.false-counts`). -/

namespace Arche.Lessons.Next.N14Orbits.FalseCounts

open Function Arche.Lessons.Next.N14Orbits.Shared
open Arche.Lessons.Next.N14Orbits.WhatMapsKeep (same_lengths)

/-- `T(a) = b`, `T(b) = c`, `T(c) = c`, with `a, b, c` written `0, 1, 2`. -/
def T : Fin 3 → Fin 3 := ![1, 2, 2]

/-- `S(a) = S(b) = S(c) = c`. -/
def S : Fin 3 → Fin 3 := ![2, 2, 2]

theorem T_late (n : ℕ) (x : Fin 3) : T^[n + 2] x = 2 := by
  induction n with
  | zero => fin_cases x <;> rfl
  | succ n ih => rw [show n + 1 + 2 = (n + 2) + 1 by omega, iterate_succ_apply', ih]; rfl

theorem S_late (n : ℕ) (x : Fin 3) : S^[n + 1] x = 2 := by
  rw [iterate_succ_apply']
  generalize S^[n] x = y
  fin_cases y <;> rfl

/-- Under `T` the point `c` is the only one that is back after `n ≥ 1` steps. -/
theorem T_returns {n : ℕ} (hn : 1 ≤ n) (x : Fin 3) : T^[n] x = x ↔ x = 2 := by
  obtain rfl | ⟨m, rfl⟩ : n = 1 ∨ ∃ m, n = m + 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr ⟨n - 2, by omega⟩
  · revert x; decide
  · rw [T_late, eq_comm]

/-- The same holds under `S`. -/
theorem S_returns {n : ℕ} (hn : 1 ≤ n) (x : Fin 3) : S^[n] x = x ↔ x = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [S_late, eq_comm]

/-- The tail of `a` under `T` has the length `2`. -/
theorem T_tail : TailCycle T 0 2 1 := by
  refine ⟨le_rfl, fun i j hij => ⟨fun he => ⟨?_, one_dvd _⟩, fun ⟨hi, _⟩ => ?_⟩⟩
  · by_contra hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · -- the point `a` never comes back
      exact absurd ((T_returns (n := j) (by omega) 0).1 he.symm) (by decide)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      rw [T_late] at he
      exact absurd he (by decide)
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    rw [T_late, T_late]

/-- Under `S` no tail is longer than `1`. -/
theorem S_tail {y : Fin 3} {t p : ℕ} (h : TailCycle S y t p) : t ≤ 1 :=
  ((h.2 1 2 (by omega)).1 (by rw [S_late 0, S_late 1])).1

/-- A conjugacy would keep the length of the tail. -/
theorem not_conjugate : ¬ ∃ h : Fin 3 → Fin 3, Bijective h ∧ Semiconj h T S := by
  rintro ⟨h, hb, hs⟩
  have := S_tail ((same_lengths hs hb.1 0 2 1).2 T_tail)
  omega

/-- The example: on three points, for every `n ≥ 1` the point `c` is the only one that is back
after `n` steps, in both systems; but `a` has a tail of length `2` under `T`, no tail under `S` is
longer than `1`, and the systems are not conjugate. -/
theorem example_properties :
    (∀ n, 1 ≤ n → (∀ x, T^[n] x = x ↔ x = 2) ∧ ∀ x, S^[n] x = x ↔ x = 2) ∧
    TailCycle T 0 2 1 ∧ (∀ y t p, TailCycle S y t p → t ≤ 1) ∧
    ¬ ∃ h : Fin 3 → Fin 3, Bijective h ∧ Semiconj h T S :=
  ⟨fun _ hn => ⟨T_returns hn, S_returns hn⟩, T_tail, fun _ _ _ => S_tail, not_conjugate⟩

/-- `top.orbits.false-counts.witness`: the claim is false. -/
theorem false_counts :
    ¬ ∀ (X Y : Type) [Finite X] [Finite Y], Nat.card X = Nat.card Y →
      ∀ (T : X → X) (S : Y → Y),
        (∀ n, 1 ≤ n → Nat.card {x // T^[n] x = x} = Nat.card {y // S^[n] y = y}) →
        ∃ h : X → Y, Bijective h ∧ Semiconj h T S := by
  intro claim
  refine not_conjugate (claim (Fin 3) (Fin 3) rfl T S fun n hn => ?_)
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x =>
    (T_returns hn x).trans (S_returns hn x).symm)

end Arche.Lessons.Next.N14Orbits.FalseCounts
