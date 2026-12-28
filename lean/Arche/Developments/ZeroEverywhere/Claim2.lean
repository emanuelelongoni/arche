import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ZeroEverywhere.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.spec.radical.zero-everywhere`, stated in the first pause of
the section "Which polynomials have an inverse?". The coefficients are compared as in the reading.
-/

open Polynomial

variable {R : Type*} [CommRing R]

/-- Comparing coefficients: `b₀ = 1`, and `bᵢ₊₁ + a bᵢ = 0`. So `bᵢ = (-a)ⁱ` for every `i`. -/
theorem coeff_eq {a : R} {g : R[X]} (h : (1 + C a * X) * g = 1) (i : ℕ) : g.coeff i = (-a) ^ i := by
  induction i with
  | zero => simpa [add_mul, mul_assoc] using congrArg (fun f : R[X] => f.coeff 0) h
  | succ i ih =>
    have := congrArg (fun f : R[X] => f.coeff (i + 1)) h
    simp only [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, coeff_one,
      Nat.succ_ne_zero, ite_false, ih] at this
    rw [pow_succ]
    linear_combination this

/-- The polynomial `b₀ + b₁X + ⋯ + b_m X^m`. -/
noncomputable def poly (m : ℕ) (b : ℕ → R) : R[X] := ∑ i ∈ Finset.range (m + 1), C (b i) * X ^ i

theorem coeff_poly (m : ℕ) (b : ℕ → R) (i : ℕ) :
    (poly m b).coeff i = if i ≤ m then b i else 0 := by
  simp [poly, coeff_C_mul, coeff_X_pow]

/-- `1 + aX` has an inverse exactly if `a` is nilpotent. -/
theorem inverse_iff (a : R) : (∃ g : R[X], (1 + C a * X) * g = 1) ↔ ∃ n : ℕ, 1 ≤ n ∧ a ^ n = 0 := by
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g.natDegree + 1, by omega, ?_⟩
    have := coeff_eq h (g.natDegree + 1)
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at this
    rw [← neg_neg a, neg_pow, ← this, mul_zero]
  · rintro ⟨n, _, h⟩
    refine isUnit_iff_exists_inv.1 (IsNilpotent.isUnit_one_add ⟨n, ?_⟩)
    rw [mul_pow, ← C_pow, h, C_0, zero_mul]

/-- The claim `m2`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (a : R),
      -- the coefficients of an inverse, and the power that is 0
      (∀ (m : ℕ) (b : ℕ → R), (1 + C a * X) * poly m b = 1 →
        (∀ i ≤ m, b i = (-a) ^ i) ∧ a ^ (m + 1) = 0) ∧
      -- 1 + aX has an inverse if and only if a is nilpotent
      ((∃ g : R[X], (1 + C a * X) * g = 1) ↔ ∃ n : ℕ, 1 ≤ n ∧ a ^ n = 0)) ∧
    -- 1 + 2X modulo 8, modulo 6 and modulo 12
    ((1 + 2 * X : (ZMod 8)[X]) * (1 - 2 * X + 4 * X ^ 2) = 1 ∧
      (¬ ∃ g : (ZMod 6)[X], (1 + 2 * X) * g = 1) ∧ ¬ ∃ g : (ZMod 12)[X], (1 + 2 * X) * g = 1) := by
  refine ⟨fun R _ a => ⟨fun m b h => ⟨fun i hi => ?_, ?_⟩, inverse_iff a⟩, ?_, fun h => ?_, fun h => ?_⟩
  · have := coeff_eq h i
    rwa [coeff_poly, ite_eq_left hi] at this
  · have := coeff_eq h (m + 1)
    rw [coeff_poly, ite_eq_right (by omega)] at this
    rw [← neg_neg a, neg_pow, ← this, mul_zero]
  · have h8 : (8 : (ZMod 8)[X]) = 0 := by
      have : C (8 : ZMod 8) = 0 := by rw [show (8 : ZMod 8) = 0 by decide, C_0]
      exact_mod_cast this
    linear_combination X ^ 3 * h8
  · obtain ⟨n, hn, h0⟩ := (inverse_iff (2 : ZMod 6)).1 (by rwa [map_ofNat C 2])
    have : ∀ n : ℕ, 1 ≤ n → (2 : ZMod 6) ^ n = 2 ∨ (2 : ZMod 6) ^ n = 4 := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact .inl (pow_one _)
      | succ n _ ih => rw [pow_succ]; rcases ih with h | h <;> rw [h] <;> decide
    rcases this n hn with h | h <;> rw [h] at h0 <;> revert h0 <;> decide
  · obtain ⟨n, hn, h0⟩ := (inverse_iff (2 : ZMod 12)).1 (by rwa [map_ofNat C 2])
    have : ∀ n : ℕ, 1 ≤ n →
        (2 : ZMod 12) ^ n = 2 ∨ (2 : ZMod 12) ^ n = 4 ∨ (2 : ZMod 12) ^ n = 8 := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact .inl (pow_one _)
      | succ n _ ih => rw [pow_succ]; rcases ih with h | h | h <;> rw [h] <;> decide
    rcases this n hn with h | h | h <;> rw [h] at h0 <;> revert h0 <;> decide

end Arche.Developments.ZeroEverywhere.Claim2
