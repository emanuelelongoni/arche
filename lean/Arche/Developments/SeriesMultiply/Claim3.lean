import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.SeriesMultiply.Claim3

open Finset Polynomial

/-!
Certificate for the claim `m3` of `dev.comb.genfun.operations.series-multiply`, stated in the problem
"Powers of two". The second part is read off from the first, as in the reading: the coefficient of
`X^n` in the product is the number of subsets of `{0, ..., k}` whose powers of two add up to `n`.
-/

/-- The product is the sum of all powers of `X` below `2^m`. -/
lemma product (m : ℕ) :
    ∏ i ∈ range m, (1 + X ^ 2 ^ i : ℤ[X]) = ∑ j ∈ range (2 ^ m), X ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, pow_succ, mul_two, sum_range_add, mul_add, mul_one, sum_mul]
    simp only [pow_add, mul_comm]

/-- The coefficient of `X^n` in the product counts subsets. -/
lemma coeff_product (m n : ℕ) :
    (∏ i ∈ range m, (1 + X ^ 2 ^ i : ℤ[X])).coeff n =
      (#{S ∈ (range m).powerset | ∑ i ∈ S, 2 ^ i = n} : ℤ) := by
  simp only [prod_one_add, prod_pow_eq_pow_sum, finsetSum_coeff, coeff_X_pow, sum_boole, eq_comm]

/-- The claim `m3`. -/
theorem certificate (k : ℕ) :
    ∏ i ∈ range (k + 1), (1 + X ^ 2 ^ i : ℤ[X]) = ∑ j ∈ range (2 ^ (k + 1)), X ^ j ∧
    ∀ n < 2 ^ (k + 1), ∃! S : Finset ℕ, S ⊆ range (k + 1) ∧ ∑ i ∈ S, 2 ^ i = n := by
  refine ⟨product _, fun n hn => ?_⟩
  have h := coeff_product (k + 1) n
  rw [product, finsetSum_coeff] at h
  simp only [coeff_X_pow, sum_ite_eq, mem_range, hn, ite_true] at h
  obtain ⟨S, hS⟩ := card_eq_one.1 (Nat.cast_eq_one.1 h.symm)
  have key (T : Finset ℕ) : (T ⊆ range (k + 1) ∧ ∑ i ∈ T, 2 ^ i = n) ↔ T = S := by
    simpa only [mem_filter, mem_powerset, mem_singleton] using Finset.ext_iff.1 hS T
  exact ⟨S, (key S).2 rfl, fun T hT => (key T).1 hT⟩

end Arche.Developments.SeriesMultiply.Claim3
