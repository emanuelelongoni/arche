import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneEquationOrNone.Claim7

/-!
Certificate for the claim `m7` of `dev.fld.extensions.one-element.one-equation-or-none`, stated in
the problem "The shortest equation of a matrix". `aeval T f` is `f(T)`, as the first part says.
-/

open Polynomial

/-- The claim `m7`. -/
theorem certificate (K : Type*) [Field K] :
    -- (a) for a square matrix `T` with `n` rows
    (∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) K),
      -- `f(T)` is `c₀ I + c₁ T + ... + cₖ Tᵏ`
      (∀ f : K[X], aeval T f = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • T ^ i) ∧
      -- some `f ≠ 0` has `f(T) = 0`
      (∃ f : K[X], f ≠ 0 ∧ aeval T f = 0) ∧
      -- and those with `f(T) = 0` are the multiples of exactly one monic polynomial
      ∃! m : K[X], m.Monic ∧ ∀ f : K[X], aeval T f = 0 ↔ m ∣ f) ∧
    -- (b) for this matrix `T` it is `X² - X`
    (X ^ 2 - X : K[X]).Monic ∧
    (∀ f : K[X], aeval (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) f = 0 ↔ X ^ 2 - X ∣ f) ∧
    -- which is not irreducible
    ¬ Irreducible (X ^ 2 - X : K[X]) ∧
    -- and `T(T - I) = 0`, although `T ≠ 0` and `T ≠ I`
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) * (!![0, 0; 0, 1] - 1) = 0 ∧
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) ≠ 0 ∧
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) ≠ 1 := by
  have split : (X ^ 2 - X : K[X]) = X * (X - 1) := by ring
  have product : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) * (!![0, 0; 0, 1] - 1) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have monic : (X ^ 2 - X : K[X]).Monic := by monicity!
  have deg : (X ^ 2 - X : K[X]).natDegree = 2 := by compute_degree!
  refine ⟨fun n T => ⟨fun f => aeval_eq_sum_range T, ?_, ?_⟩, monic, fun f => ⟨fun h => ?_, ?_⟩,
    ?_, product, ?_, ?_⟩
  · exact ⟨minpoly K T, minpoly.ne_zero_of_finite K T, minpoly.aeval K T⟩
  · have mon : (minpoly K T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
    refine ⟨minpoly K T, ⟨mon, fun f => minpoly.dvd_iff.symm⟩, ?_⟩
    rintro m ⟨hm, h⟩
    exact eq_of_monic_of_associated hm mon (associated_of_dvd_dvd
      ((h _).mp (minpoly.aeval K T)) (minpoly.dvd_iff.mpr ((h m).mpr dvd_rfl)))
  · -- the remainder `r = c₀ + c₁ X` has `r(T) = 0`, so `c₀ = 0` and `c₀ + c₁ = 0`
    have small : (f %ₘ (X ^ 2 - X)).natDegree < 2 := by
      have := natDegree_modByMonic_lt f monic fun e => by rw [e, natDegree_one] at deg; omega
      rwa [deg] at this
    have value : aeval (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) (f %ₘ (X ^ 2 - X)) = 0 := by
      have e := congrArg (aeval (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K))
        (modByMonic_add_div f (X ^ 2 - X))
      rw [map_add, map_mul, split, map_mul, map_sub, aeval_X, map_one, product, zero_mul,
        add_zero, h, ← split] at e
      exact e
    rw [aeval_eq_sum_range' small, Finset.sum_range_succ, Finset.sum_range_one] at value
    have h0 := congrFun (congrFun value 0) 0
    have h1 := congrFun (congrFun value 1) 1
    simp at h0 h1
    rw [h0, zero_add] at h1
    rw [← modByMonic_eq_zero_iff_dvd monic]
    ext i
    match i with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | i + 2 => rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  · rintro ⟨q, rfl⟩
    rw [map_mul, split, map_mul, map_sub, aeval_X, map_one, product, zero_mul]
  · intro irr
    rcases irr.isUnit_or_isUnit split with h | h
    · exact not_isUnit_X h
    · exact not_isUnit_X_sub_C (1 : K) (by simpa using h)
  · intro h
    simpa using congrFun (congrFun h 1) 1
  · intro h
    simpa using congrFun (congrFun h 0) 0

end Arche.Developments.OneEquationOrNone.Claim7
