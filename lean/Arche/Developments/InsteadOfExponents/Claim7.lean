import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.free.monoid.instead-of-exponents`, stated in the problem "Two other dice".
A die is the list of the numbers on its six faces.
-/

open Polynomial Finset

/-- In how many of the `36` cases two dice give the sum `k`. -/
def ways (a b : Fin 6 → ℕ) (k : ℕ) : ℕ := (univ.filter fun p : Fin 6 × Fin 6 => a p.1 + b p.2 = k).card

theorem ways_eq (a b : Fin 6 → ℕ) (k : ℕ) :
    ways a b k = ((univ : Finset (Fin 6 × Fin 6)).val.map fun p => a p.1 + b p.2).count k := by
  rw [Multiset.count_map, ways, card_def, filter_val]
  simp only [eq_comm]

/-- The claim `m7`. -/
theorem certificate :
    ((∑ i ∈ Icc 1 6, X ^ i : ℤ[X]) = X * (X + 1) * (X ^ 2 + X + 1) * (X ^ 2 - X + 1) ∧
      (X * (X + 1) * (X ^ 2 + X + 1) : ℤ[X]) = X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 ∧
      (X * (X + 1) * (X ^ 2 + X + 1) * (X ^ 2 - X + 1) ^ 2 : ℤ[X]) =
        X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8) ∧
    ∀ k : ℕ, ways ![1, 2, 2, 3, 3, 4] ![1, 3, 4, 5, 6, 8] k = ways ![1, 2, 3, 4, 5, 6] ![1, 2, 3, 4, 5, 6] k := by
  refine ⟨⟨?_, by ring, by ring⟩, fun k => ?_⟩
  · rw [show Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    simp
    ring
  · rw [ways_eq, ways_eq]
    congr 1
    decide +kernel

end Arche.Developments.InsteadOfExponents.Claim7
