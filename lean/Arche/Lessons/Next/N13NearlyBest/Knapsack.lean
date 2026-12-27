import Arche.Lessons.Next.N13NearlyBest.Gaps
import Arche.Lessons.Next.N13NearlyBest.KnapsackTable

/-!
# The bag: hard exactly, easy nearly

The two parts of `comb.approx.knapsack` together.
-/

namespace Arche.Lessons.Next.N13NearlyBest.Knapsack

open Finset TauCeti.Computability
open Complexity.Loops (Word)
open KnapsackTable (method)

/-- comb.approx.knapsack.proof. (a) An algorithm for the best value in polynomial time gives
`P = NP`. (b) The method finds a set that fits and has at least `(1 - ε)` times the best value, with
at most `C n³/ε` additions, comparisons and roundings. -/
theorem knapsack :
    ((∃ A : Word → Word, IsPolyTime A ∧ Gaps.ComputesOpt A) → Gaps.PEqNP) ∧
    ∃ C : ℚ, ∀ (n : ℕ) (w v : Fin n → ℕ) (W opt : ℕ), 1 ≤ n → (∀ i, 0 < w i) → (∀ i, 0 < v i) →
      (∀ i, w i ≤ W) → HalfBag.IsOpt w v W opt → ∀ ε : ℚ, 0 < ε → ε < 1 →
        (method w v W ε).result.Nodup ∧
        ∑ i ∈ (method w v W ε).result.toFinset, w i ≤ W ∧
        (1 - ε) * opt ≤ ∑ i ∈ (method w v W ε).result.toFinset, (v i : ℚ) ∧
        ((method w v W ε).cost : ℚ) ≤ C * (n ^ 3 / ε) :=
  ⟨fun ⟨_, hA, h⟩ => Gaps.knapsack_a hA h, 22, fun n w v W opt hn _ hv hW hopt ε h0 h1 =>
    KnapsackTable.part_b n hn w v W opt hv hW hopt ε h0 h1⟩

end Arche.Lessons.Next.N13NearlyBest.Knapsack
