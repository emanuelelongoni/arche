import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OneName.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.bases.basis.one-name`, stated in the opening: the sum of
the squares by the columns of Pascal's triangle. `n.choose k` is the binomial coefficient, and
`Finset.range N` is the set of the numbers from 0 to `N - 1`.
-/

/-- The first `N` numbers of a column of Pascal's triangle have the sum that stands one step down
and one step to the right of the last of them. -/
theorem sum_column (N k : ℕ) : ∑ n ∈ Finset.range N, n.choose k = N.choose (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' N k, add_comm]

/-- A square is a combination of two numbers of Pascal's triangle. -/
theorem sq_eq (n : ℕ) : n ^ 2 = n.choose 1 + 2 * n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := Nat.choose_succ_succ' n 1
    rw [Nat.choose_one_right] at ih h1 ⊢
    rw [h1, add_sq, ih]
    ring

/-- The sum of the first `N` squares, beginning with the square of 0. -/
theorem sum_sq (N : ℕ) : ∑ n ∈ Finset.range N, n ^ 2 = N.choose 2 + 2 * N.choose 3 := by
  simp only [sq_eq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_column]

/-- The claim `m1`. -/
theorem certificate :
    -- the sum of the first `N` numbers of a column
    (∀ N k : ℕ, ∑ n ∈ Finset.range N, n.choose k = N.choose (k + 1)) ∧
    -- the new name of a square
    (∀ n : ℕ, n ^ 2 = n.choose 1 + 2 * n.choose 2) ∧
    -- the sum of the squares
    (∀ N : ℕ, ∑ n ∈ Finset.range N, n ^ 2 = N.choose 2 + 2 * N.choose 3) ∧
    -- the numbers for `N = 100`
    (Nat.choose 100 2 = 4950 ∧ 2 * Nat.choose 100 3 = 323400 ∧ 4950 + 323400 = 328350 ∧
      ∑ n ∈ Finset.range 100, n ^ 2 = 328350) := by
  have h2 : Nat.choose 100 2 = 4950 := by norm_num [Nat.choose]
  have h3 : 2 * Nat.choose 100 3 = 323400 := by norm_num [Nat.choose]
  exact ⟨sum_column, sq_eq, sum_sq, h2, h3, by norm_num, by rw [sum_sq, h2, h3]⟩

end Arche.Developments.OneName.Claim1
