import Arche.Lessons.Next.N13Machines.OneRegister
import Mathlib.Data.Nat.Prime.Infinite

/-! Three sets of numbers, tested with the theorem on one register. -/
namespace Arche.Lessons.Next.N13Machines.WhichSets
open OneRegister
open Arche.Lessons.MachinesAndEquations.Shared (Machine)

/-- Step 1: the squares. -/
lemma squares : ¬ EventuallyPeriodic {x | ∃ m, x = m ^ 2} := by
  rintro ⟨N, d, hd, h⟩
  obtain ⟨m, hN, hm⟩ : ∃ m, N ≤ m ∧ d ≤ m := ⟨max N d, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨n, hn⟩ := (h (m ^ 2) (by nlinarith)).mp ⟨m, rfl⟩
  -- `m² < m² + d < (m + 1)²`
  have h1 : m < n := lt_of_pow_lt_pow_left₀ 2 (by omega) (by omega)
  have h2 : n < m + 1 := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
  omega

/-- Step 2: all numbers from `30` on are sums. -/
lemma sums_from (x : ℕ) (hx : 30 ≤ x) : ∃ a b c, x = 6 * a + 10 * b + 15 * c := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  by_cases h : x < 36
  · obtain rfl | rfl | rfl | rfl | rfl | rfl :
        x = 30 ∨ x = 31 ∨ x = 32 ∨ x = 33 ∨ x = 34 ∨ x = 35 := by omega
    exacts [⟨5, 0, 0, rfl⟩, ⟨1, 1, 1, rfl⟩, ⟨2, 2, 0, rfl⟩, ⟨3, 0, 1, rfl⟩, ⟨4, 1, 0, rfl⟩,
      ⟨0, 2, 1, rfl⟩]
  · obtain ⟨a, b, c, e⟩ := ih (x - 6) (by omega) (by omega)
    exact ⟨a + 1, b, c, by omega⟩

lemma sums : EventuallyPeriodic {x | ∃ a b c, x = 6 * a + 10 * b + 15 * c} :=
  ⟨30, 1, le_rfl, fun x hx => iff_of_true (sums_from x hx) (sums_from (x + 1) (by omega))⟩

/-- Step 3: the primes. -/
lemma primes : ¬ EventuallyPeriodic {x | x.Prime} := by
  rintro ⟨N, d, hd, h⟩
  obtain ⟨p, hN, hp⟩ := Nat.exists_infinite_primes N
  have all : ∀ k, (p + k * d).Prime := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      have := (h (p + k * d) (by omega)).mp ih
      rwa [show p + (k + 1) * d = p + k * d + d by ring]
  have := all p
  rw [show p + p * d = p * (1 + d) by ring] at this
  exact Nat.not_prime_mul hp.ne_one (by omega) this

/-- x.logic.machines.which-sets.solution. Among the squares, the sums `6a + 10b + 15c` and the
primes, only the sums belong to a machine with one register. -/
theorem which_sets :
    (¬ ∃ p, Machine 1 p ∧ Accepted p = {x | ∃ m, x = m ^ 2}) ∧
    (∃ p, Machine 1 p ∧ Accepted p = {x | ∃ a b c, x = 6 * a + 10 * b + 15 * c}) ∧
    ¬ ∃ p, Machine 1 p ∧ Accepted p = {x | x.Prime} :=
  ⟨fun h => squares ((one_register _).mp h), (one_register _).mpr sums,
    fun h => primes ((one_register _).mp h)⟩

end Arche.Lessons.Next.N13Machines.WhichSets
