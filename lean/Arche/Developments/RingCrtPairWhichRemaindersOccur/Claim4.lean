import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim4
open Polynomial

/-!
Certificate for the claim `m4` of `dev.ring.crt.pair.which-remainders-occur`, stated in the section
"Two values of a polynomial".

As in the text, both facts about an arbitrary polynomial are read off from its terms:
`f - f(c)` is a multiple of `x - c` because each `x ^ k - c ^ k` is one, and `f(1) - f(-1)` is even
because a term `a x ^ k` has the values `a` and `a` at `1` and `-1` if `k` is even, and `a` and `-a`
if `k` is odd.
-/

/-- `f - f(c)` is a sum of multiples of `x ^ k - c ^ k`, and `x - c` divides each of these. -/
theorem dvd_sub_value (c : ℤ) (f : ℤ[X]) : X - C c ∣ f - C (f.eval c) := by
  have h : f - C (f.eval c) =
      ∑ k ∈ Finset.range (f.natDegree + 1), C (f.coeff k) * (X ^ k - C c ^ k) := by
    conv_lhs => rw [eval_eq_sum_range, f.as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, mul_sub, Finset.sum_sub_distrib]
    simp only [← map_pow, ← map_mul, ← map_sum, ← eval_eq_sum_range, ← as_sum_range_C_mul_X_pow]
  rw [h]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (sub_dvd_pow_sub_pow X (C c) k) _

/-- The value `f(c)` is the only integer `u` for which `x - c` divides `f - u`. -/
theorem value_iff (c u : ℤ) (f : ℤ[X]) : f.eval c = u ↔ X - C c ∣ f - C u := by
  constructor
  · rintro rfl
    exact dvd_sub_value c f
  · rintro ⟨q, h⟩
    have := congrArg (eval c) h
    simpa [sub_eq_zero] using this

/-- The difference of the values of a term at `1` and at `-1` is `0` or twice the coefficient. -/
theorem term_even (a : ℤ) (k : ℕ) : 2 ∣ a * 1 ^ k - a * (-1) ^ k := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, one_pow, sub_self]
    exact dvd_zero 2
  · rw [hk.neg_one_pow, one_pow]
    exact ⟨a, by ring⟩

theorem difference_even (f : ℤ[X]) : 2 ∣ f.eval 1 - f.eval (-1) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => term_even (f.coeff k) k

/-- The claim `m4`. -/
theorem certificate :
    (∀ (c : ℤ) (f : ℤ[X]), X - C c ∣ f - C (f.eval c)) ∧
    (∀ (c u : ℤ) (f : ℤ[X]), f.eval c = u ↔ X - C c ∣ f - C u) ∧
    (∀ f : ℤ[X], 2 ∣ f.eval 1 - f.eval (-1)) ∧
    (∀ u v k : ℤ, u - v = 2 * k →
      (C u + C k * (X - 1)).eval 1 = u ∧ (C u + C k * (X - 1)).eval (-1) = v) ∧
    (∀ u v : ℚ,
      (C (1 / 2 * u) * (1 + X) + C (1 / 2 * v) * (1 - X)).eval 1 = u ∧
      (C (1 / 2 * u) * (1 + X) + C (1 / 2 * v) * (1 - X)).eval (-1) = v) := by
  refine ⟨dvd_sub_value, value_iff, difference_even, fun u v k h => ⟨by simp, ?_⟩,
    fun u v => ⟨?_, ?_⟩⟩
  · simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    linarith
  · simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    ring
  · simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
    ring

end Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim4
