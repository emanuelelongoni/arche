import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoKinds.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.content.inheritance.two-kinds`.

An element is irreducible if it is not a unit and is not a product of two elements that are not units.
-/

open Polynomial

/-- A prime number is an irreducible constant. -/
theorem irreducible_const {p : ℤ} (hp : Prime p) : Irreducible (C p : ℤ[X]) :=
  (prime_C_iff.2 hp).irreducible

/-- The claim `m2`. -/
theorem certificate :
    -- the factorisation of the example
    ((6 * X ^ 2 + 30 * X + 36 : ℤ[X]) = 2 * 3 * ((X + 2) * (X + 3))) ∧
    -- the four factors are irreducible in `ℤ[X]`
    (Irreducible (2 : ℤ[X]) ∧ Irreducible (3 : ℤ[X]) ∧ Irreducible (X + 2 : ℤ[X]) ∧
      Irreducible (X + 3 : ℤ[X])) ∧
    -- in `ℚ[X]` the numbers `2` and `3` are units, and `X + 2` and `X + 3` are irreducible
    (IsUnit (2 : ℚ[X]) ∧ IsUnit (3 : ℚ[X]) ∧ Irreducible (X + 2 : ℚ[X]) ∧
      Irreducible (X + 3 : ℚ[X])) ∧
    -- `X` is not `2q`
    (¬ ∃ q r : ℤ[X], X = 2 * q + r ∧ r = 0) ∧
    -- so `X` cannot be divided by `2` with a remainder of smaller degree
    ¬ ∃ q r : ℤ[X], X = 2 * q + r ∧ r.degree < (2 : ℤ[X]).degree := by
  have hX : ¬ ∃ q r : ℤ[X], X = 2 * q + r ∧ r = 0 := by
    rintro ⟨q, r, h, rfl⟩
    have h1 : (2 : ℤ) ∣ (X : ℤ[X]).coeff 1 :=
      (C_dvd_iff_dvd_coeff 2 _).1 ⟨q, by rw [map_ofNat, h, add_zero]⟩ 1
    rw [coeff_X_one] at h1
    omega
  refine ⟨by ring, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hX, ?_⟩
  · simpa using irreducible_const Int.prime_two
  · simpa using irreducible_const Int.prime_three
  · simpa using (monic_X_add_C (2 : ℤ)).irreducible_of_degree_eq_one (degree_X_add_C _)
  · simpa using (monic_X_add_C (3 : ℤ)).irreducible_of_degree_eq_one (degree_X_add_C _)
  · rw [← map_ofNat C 2]
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 two_ne_zero)
  · rw [← map_ofNat C 3]
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 three_ne_zero)
  · rw [← map_ofNat C 2]
    exact irreducible_of_degree_eq_one (degree_X_add_C _)
  · rw [← map_ofNat C 3]
    exact irreducible_of_degree_eq_one (degree_X_add_C _)
  · rintro ⟨q, r, h, hr⟩
    refine hX ⟨q, r, h, ?_⟩
    rw [← map_ofNat C 2, degree_C two_ne_zero] at hr
    exact degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hr)

end Arche.Developments.TwoKinds.Claim2
