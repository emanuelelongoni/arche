import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AnyValues.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.bases.maps.any-values`, stated in the section
"What the values tell about the map" and in its pause.
-/

open Polynomial

/-- A linear map on the polynomials is determined by its values at the powers of `X`. -/
theorem ext_pow {S T : ℚ[X] →ₗ[ℚ] ℚ[X]} (h : ∀ n : ℕ, S (X ^ n) = T (X ^ n)) : S = T := by
  refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
  simpa [Polynomial.monomial_one_right_eq_X_pow] using h n

/-- Every polynomial over the rational numbers is a derivative. -/
theorem derivative_surjective : Function.Surjective (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    simp [this]

/-- The claim `m6`. -/
theorem certificate :
    -- the derivative
    (Function.Surjective (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) ∧
      ¬ Function.Injective (derivative : ℚ[X] →ₗ[ℚ] ℚ[X])) ∧
    -- there is exactly one linear map with `X^n ↦ X^(n+1)`; it is injective and misses 1
    (∃! T : ℚ[X] →ₗ[ℚ] ℚ[X], ∀ n : ℕ, T (X ^ n) = X ^ (n + 1)) ∧
    (∀ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ n : ℕ, T (X ^ n) = X ^ (n + 1)) →
      Function.Injective T ∧ ¬ ∃ p, T p = 1) ∧
    -- there is exactly one linear map with `X^n ↦ X^(2n)`; it is injective and misses each
    -- odd power
    (∃! T : ℚ[X] →ₗ[ℚ] ℚ[X], ∀ n : ℕ, T (X ^ n) = X ^ (2 * n)) ∧
    (∀ T : ℚ[X] →ₗ[ℚ] ℚ[X], (∀ n : ℕ, T (X ^ n) = X ^ (2 * n)) →
      Function.Injective T ∧ ∀ k : ℕ, ¬ ∃ p, T p = X ^ (2 * k + 1)) := by
  have hA : ∀ n : ℕ, LinearMap.mulLeft ℚ (X : ℚ[X]) (X ^ n) = X ^ (n + 1) := fun n => by
    rw [LinearMap.mulLeft_apply, pow_succ']
  have hB : ∀ n : ℕ, (expand ℚ 2).toLinearMap (X ^ n : ℚ[X]) = X ^ (2 * n) := fun n => by
    simp [pow_mul]
  refine ⟨⟨derivative_surjective, fun h => ?_⟩,
    ⟨_, hA, fun T hT => ext_pow fun n => (hT n).trans (hA n).symm⟩, fun T hT => ?_,
    ⟨_, hB, fun T hT => ext_pow fun n => (hT n).trans (hB n).symm⟩, fun T hT => ?_⟩
  · exact one_ne_zero (h (show derivative (1 : ℚ[X]) = derivative 0 by simp))
  · obtain rfl : T = LinearMap.mulLeft ℚ X := ext_pow fun n => (hT n).trans (hA n).symm
    refine ⟨fun p q h => mul_left_cancel₀ X_ne_zero h, ?_⟩
    rintro ⟨p, hp⟩
    have h := congrArg (fun q : ℚ[X] => q.coeff 0) hp
    simp at h
  · obtain rfl : T = (expand ℚ 2).toLinearMap := ext_pow fun n => (hT n).trans (hB n).symm
    refine ⟨expand_injective two_pos, ?_⟩
    rintro k ⟨p, hp⟩
    have h := congrArg (fun q : ℚ[X] => q.coeff (2 * k + 1)) hp
    simp only [AlgHom.toLinearMap_apply, coeff_expand two_pos, coeff_X_pow_self] at h
    rw [ite_eq_right (by omega)] at h
    exact zero_ne_one h

end Arche.Developments.AnyValues.Claim6
