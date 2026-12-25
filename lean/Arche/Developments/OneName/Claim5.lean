import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arche.Developments.OneName.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.bases.basis.one-name`: the polynomials `x ^ k / k!` over
the rational numbers, and Taylor's formula for polynomials.
-/

open Polynomial

/-- The polynomial `x ^ k / k!`. -/
noncomputable def taylorMonomial (k : ℕ) : ℚ[X] := C ((k.factorial : ℚ)⁻¹) * X ^ k

/-- The derivatives walk down the list. -/
theorem derivative_taylorMonomial_succ (k : ℕ) :
    derivative (taylorMonomial (k + 1)) = taylorMonomial k := by
  have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [taylorMonomial, taylorMonomial, derivative_C_mul_X_pow, Nat.add_sub_cancel]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Two polynomials with the same derivative and the same value at 0 are equal. -/
theorem eq_of_derivative_eq {p q : ℚ[X]} (hd : derivative p = derivative q)
    (h0 : p.eval 0 = q.eval 0) : p = q := by
  have h : derivative (p - q) = 0 := by rw [derivative_sub, hd, sub_self]
  have hc := eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h)
  rw [coeff_zero_eq_eval_zero, eval_sub, h0, sub_self, C_0] at hc
  exact sub_eq_zero.1 hc

/-- Taylor's formula for polynomials of degree at most `d`. -/
theorem eq_sum_taylorMonomial {d : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ d) :
    p = ∑ k ∈ Finset.range (d + 1), C ((derivative^[k] p).eval 0) * taylorMonomial k := by
  conv_lhs => rw [as_sum_range' p (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    taylorMonomial, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, nsmul_eq_mul]
  congr 1
  field_simp

/-- The claim `m5`. -/
theorem certificate :
    -- the conditions of the page hold for `x ^ k / k!` and for no other list of polynomials
    (∀ q : ℕ → ℚ[X],
      (q 0 = 1 ∧ (∀ k, 1 ≤ k → derivative (q k) = q (k - 1)) ∧ ∀ k, 1 ≤ k → (q k).eval 0 = 0) ↔
        ∀ k, q k = C ((k.factorial : ℚ)⁻¹) * X ^ k) ∧
    -- Taylor's formula
    (∀ (d : ℕ) (p : ℚ[X]), p.natDegree ≤ d →
      p = ∑ k ∈ Finset.range (d + 1),
        C ((derivative^[k] p).eval 0) * (C ((k.factorial : ℚ)⁻¹) * X ^ k)) := by
  refine ⟨fun q => ⟨?_, fun h => ?_⟩, fun d p => eq_sum_taylorMonomial⟩
  · rintro ⟨h0, hd, hz⟩ k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      refine eq_of_derivative_eq ?_ ?_
      · rw [hd (k + 1) (Nat.le_add_left 1 k), Nat.add_sub_cancel, ih]
        exact (derivative_taylorMonomial_succ k).symm
      · rw [hz (k + 1) (Nat.le_add_left 1 k)]
        simp
  · refine ⟨by simp [h], fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [h, h, Nat.add_sub_cancel]
      exact derivative_taylorMonomial_succ k
    · rw [h]
      simp [Nat.one_le_iff_ne_zero.1 hk]

end Arche.Developments.OneName.Claim5
