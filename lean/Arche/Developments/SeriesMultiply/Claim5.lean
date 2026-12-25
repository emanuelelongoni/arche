import Arche.Lessons.First.W9Series.Operations
import Mathlib.Algebra.Polynomial.Coeff

set_option autoImplicit false

namespace Arche.Developments.SeriesMultiply.Claim5

open Finset Arche.Lessons.First.W9Series.Operations

/-!
Certificate for the claim `m5` of `dev.comb.genfun.operations.series-multiply`, stated in the pause on
objects of size 0 and in the section "An endless polynomial".

A family is a type `α` with a size `s : α → ℕ`, and `seqSize s l` is the sum of the sizes of the
objects in the finite sequence `l`.
-/

/-- The claim `m5`. -/
theorem certificate :
    -- an object of size 0 gives infinitely many finite sequences of size 0
    (∀ (α : Type*) (s : α → ℕ), (∃ e, s e = 0) → Infinite {l : List α // seqSize s l = 0}) ∧
    -- `1 - 1` has no inverse, and `1 - 2` has the inverse `-1`
    (¬ ∃ B : PowerSeries ℤ, (1 - 1) * B = 1) ∧ ((1 - 2) * (-1) : PowerSeries ℤ) = 1 ∧
    -- the teams
    (∀ m n : ℕ, ((1 + Polynomial.X) ^ m * (1 + Polynomial.X) ^ n : Polynomial ℤ) =
      (1 + Polynomial.X) ^ (m + n)) ∧
    -- the coefficient of `X^k`
    (∀ m n k : ℕ, ((1 + Polynomial.X) ^ m * (1 + Polynomial.X) ^ n : Polynomial ℤ).coeff k =
      ((∑ i ∈ range (k + 1), m.choose i * n.choose (k - i) : ℕ) : ℤ)) ∧
    (∀ m n k : ℕ, ∑ i ∈ range (k + 1), m.choose i * n.choose (k - i) = (m + n).choose k) := by
  have co (m n k : ℕ) : ((1 + Polynomial.X) ^ m * (1 + Polynomial.X) ^ n : Polynomial ℤ).coeff k =
      ((∑ i ∈ range (k + 1), m.choose i * n.choose (k - i) : ℕ) : ℤ) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Polynomial.coeff_one_add_X_pow]
  refine ⟨fun α s ⟨e, he⟩ => repeated e he, by simp, by norm_num, fun m n => (pow_add _ m n).symm,
    co, fun m n k => ?_⟩
  -- read `(1 + X)^m (1 + X)^n = (1 + X)^(m + n)` at `X^k`
  have h := co m n k
  rw [← pow_add, Polynomial.coeff_one_add_X_pow] at h
  exact (Nat.cast_injective h).symm

end Arche.Developments.SeriesMultiply.Claim5
