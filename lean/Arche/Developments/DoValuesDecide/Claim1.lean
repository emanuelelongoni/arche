import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.DoValuesDecide.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.free.values.do-values-decide`, stated in the opening and in the problem "Two questions, or any number", part (a).
`ℕ[X]` is the set of polynomials whose coefficients are natural numbers, `0` included.
-/

open Polynomial

/-- No coefficient is larger than the value at `1`, which is the sum of the coefficients. -/
theorem coeff_le (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases h : i ∈ p.support
  · exact Finset.single_le_sum (f := p.coeff) (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.1 h]
    exact Nat.zero_le _

/-- The value at `N` is the constant term plus `N` times the value of the rest. -/
theorem eval_split (p : ℕ[X]) (N : ℕ) : p.eval N = N * p.divX.eval N + p.coeff 0 := by
  conv_lhs => rw [← divX_mul_X_add p]
  rw [eval_add, eval_mul, eval_X, eval_C, mul_comm]

/-- If all coefficients are less than `N`, the coefficient of `X ^ i` is the remainder on division by `N` of the quotient of the value at `N` by `N ^ i`.
For `N ≥ 2` these are the digits of the value at `N` in base `N`. For `N = 1` all are `0`. -/
theorem digit {N : ℕ} (i : ℕ) : ∀ p : ℕ[X], (∀ j, p.coeff j < N) →
    p.coeff i = p.eval N / N ^ i % N := by
  induction i with
  | zero =>
    intro p h
    rw [pow_zero, Nat.div_one, eval_split, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    intro p h
    have hN : 0 < N := (Nat.zero_le _).trans_lt (h 0)
    have e : p.eval N / N = p.divX.eval N := by
      rw [eval_split, Nat.mul_add_div hN, Nat.div_eq_of_lt (h 0), add_zero]
    rw [← coeff_divX, ih p.divX fun j => by rw [coeff_divX]; exact h _, ← e, Nat.div_div_eq_div_mul,
      pow_succ']

/-- The value `s` at `1` and the value at one number `N > s` determine the polynomial. -/
theorem unique {p q : ℕ[X]} {N : ℕ} (h1 : p.eval 1 = q.eval 1) (hN : p.eval 1 < N)
    (h : p.eval N = q.eval N) : p = q := by
  ext i
  rw [digit i p fun j => (coeff_le p j).trans_lt hN,
    digit i q fun j => (coeff_le q j).trans_lt (h1 ▸ hN), h]

/-- The claim `m1`. -/
theorem certificate :
    (∀ (p q : ℕ[X]) (s N : ℕ), p.eval 1 = s → q.eval 1 = s → s < N → p.eval N = q.eval N → p = q) ∧
    -- for `N ≥ 2` the coefficients are the digits in base `N`, and for `N = 1` all are `0`
    (∀ (p : ℕ[X]) (N : ℕ), p.eval 1 < N → ∀ i, p.coeff i < N ∧ p.coeff i = p.eval N / N ^ i % N) ∧
    (∀ p : ℕ[X], p.eval 1 = 9 ∧ p.eval 10 = 3024 ↔ p = 3 * X ^ 3 + 2 * X + 4) ∧
    -- no two places that are fixed beforehand are enough for all these polynomials
    (∀ a b : ℕ, (X ^ 2 + C (a * b) : ℕ[X]) ≠ C (a + b) * X ∧
      (X ^ 2 + C (a * b) : ℕ[X]).eval a = (C (a + b) * X : ℕ[X]).eval a ∧
      (X ^ 2 + C (a * b) : ℕ[X]).eval b = (C (a + b) * X : ℕ[X]).eval b) ∧
    ((X ^ 2 + C (1 * 10) : ℕ[X]).eval 1 = 11 ∧ (C (1 + 10) * X : ℕ[X]).eval 1 = 11 ∧
      (X ^ 2 + C (1 * 10) : ℕ[X]).eval 10 = 110 ∧ (C (1 + 10) * X : ℕ[X]).eval 10 = 110) := by
  have v1 : (3 * X ^ 3 + 2 * X + 4 : ℕ[X]).eval 1 = 9 := by simp
  have v10 : (3 * X ^ 3 + 2 * X + 4 : ℕ[X]).eval 10 = 3024 := by simp
  refine ⟨fun p q s N hp hq hs h => unique (hp.trans hq.symm) (hp ▸ hs) h,
    fun p N h i => ⟨(coeff_le p i).trans_lt h, digit i p fun j => (coeff_le p j).trans_lt h⟩,
    fun p => ⟨fun h => unique (N := 10) (h.1.trans v1.symm) (by rw [h.1]; decide)
      (h.2.trans v10.symm), ?_⟩, fun a b => ⟨fun h => ?_, ?_, ?_⟩, ?_⟩
  · rintro rfl
    exact ⟨v1, v10⟩
  · have := congrArg (fun p : ℕ[X] => p.coeff 2) h
    simp at this
  · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring
  · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring
  · simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    decide

end Arche.Developments.DoValuesDecide.Claim1
