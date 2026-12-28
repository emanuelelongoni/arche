import Mathlib
import Arche.Lessons.Next.N5Primes.Avoiding

/-! The reciprocals of the primes have no bounded sum, from the theorem on shares.

The imports are `Avoiding` and what it imports. None of them contains a certificate of
`nt.primes.reciprocals`; `Shares`, which does import one, must not be imported here. -/

namespace Arche.Lessons.Next.N5Primes.ByShares
open Finset Filter Topology SharedShares Avoiding

/-- Step 1. Only the number `1` is counted, so the quotient tends to `0`. -/
lemma step_one : (∀ x : ℝ, 1 ≤ x → number (Avoids P) x = 1) ∧
    Tendsto (fun x : ℝ => (number (Avoids P) x : ℝ) / x) atTop (𝓝 0) :=
  ⟨fun _ => alone, alone_share⟩

/-- Step 2. With bounded sums the quotient would tend to a positive number. -/
lemma step_two : ¬ BddAbove (sums P) := by
  intro bounded
  obtain ⟨-, lim, iff⟩ := avoiding.1 P fun _ h => h
  have positive : 0 < delta P := iff.mpr bounded
  exact positive.ne' (tendsto_nhds_unique lim step_one.2)

/-- `nt.primes.reciprocals.proof-by-shares`. For every real `C` there is a finite set of primes
whose reciprocals have a sum greater than `C`. The second part is the comparison in the statement:
the reciprocals of the squares have a bounded sum. -/
theorem reciprocals :
    (∀ C : ℝ, ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ C < ∑ p ∈ S, 1 / (p : ℝ)) ∧
    ∃ B : ℝ, ∀ T : Finset ℕ, ∑ n ∈ T, 1 / (n : ℝ) ^ 2 ≤ B := by
  refine ⟨fun C => ?_, 2, squares_le⟩
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := not_bddAbove_iff.mp step_two C
  exact ⟨S, fun p hp => hS hp, h⟩

end Arche.Lessons.Next.N5Primes.ByShares
