import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.free.monoid.instead-of-exponents`, stated in the opening.
-/

open Polynomial Finset

/-- The coefficient of `X ^ k` in the square of the die counts the pairs with the sum `k`. -/
theorem coeff_square (k : ℕ) : ((∑ i ∈ Icc 1 6, X ^ i : ℤ[X]) ^ 2).coeff k =
    ((Icc 1 6 ×ˢ Icc 1 6).filter fun p : ℕ × ℕ => p.1 + p.2 = k).card := by
  rw [pow_two, sum_mul_sum, ← sum_product', finsetSum_coeff, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← pow_add, coeff_X_pow]
  simp only [eq_comm (a := k), Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- The claim `m1`. -/
theorem certificate :
    (∀ k : ℕ, ((∑ i ∈ Icc 1 6, X ^ i : ℤ[X]) ^ 2).coeff k =
      ((Icc 1 6 ×ˢ Icc 1 6).filter fun p : ℕ × ℕ => p.1 + p.2 = k).card) ∧
    ((∑ i ∈ Icc 1 6, X ^ i : ℤ[X]) ^ 2).coeff 7 = 6 ∧
    (List.range' 2 11).map (fun k => ((∑ i ∈ Icc 1 6, X ^ i : ℤ[X]) ^ 2).coeff k) =
      [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1] ∧
    -- no other power occurs
    ∀ k : ℕ, k < 2 ∨ 12 < k → ((∑ i ∈ Icc 1 6, X ^ i : ℤ[X]) ^ 2).coeff k = 0 := by
  simp only [coeff_square]
  refine ⟨fun _ => trivial, by decide, by decide, fun k hk => ?_⟩
  rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
  intro p hp
  simp only [mem_product, mem_Icc] at hp
  omega

end Arche.Developments.InsteadOfExponents.Claim1
