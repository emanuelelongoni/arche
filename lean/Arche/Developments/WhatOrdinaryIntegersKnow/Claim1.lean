import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOrdinaryIntegersKnow.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.whole.norm.what-ordinary-integers-know`, stated in the
opening and in the pause on `1/γ`.

"Algebraic integer" is `IsIntegral ℤ`: a root of a monic polynomial with integer coefficients.
-/

open Polynomial

/-- There is exactly one real number with the cube 2. -/
theorem exists_cube_root : ∃! θ : ℝ, θ ^ 3 = 2 := by
  refine ⟨(2 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num), ?_⟩
  intro y hy
  have h : ((2 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹) ^ 3 = 2 :=
    Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective (hy.trans h.symm)

/-- No rational number has the cube 2. -/
theorem no_rational (q : ℚ) : q ^ 3 ≠ 2 := by
  intro h
  have hr : ((q : ℝ)) ^ 3 = ((2 : ℤ) : ℝ) := by exact_mod_cast h
  refine irrational_nrt_of_notint_nrt 3 2 hr ?_ (by norm_num) ⟨q, rfl⟩
  rintro ⟨z, hz⟩
  rw [hz] at hr
  have hz' : z ^ 3 = 2 := by exact_mod_cast hr
  have h1 : 1 < z := by
    by_contra hc
    have : z ≤ 1 := by omega
    nlinarith [sq_nonneg (z + 1), sq_nonneg z]
  nlinarith [sq_nonneg (z + 2), mul_self_nonneg (z - 2)]

/-- A monic rational polynomial of degree 3 without a rational root is the minimal polynomial of
each of its roots. -/
theorem minpoly_cubic {L : Type*} [Field L] [Algebra ℚ L] (p q r : ℚ) (z : L)
    (no : ∀ x : ℚ, x ^ 3 + p * x ^ 2 + q * x + r ≠ 0)
    (root : aeval z (X ^ 3 + C p * X ^ 2 + C q * X + C r : ℚ[X]) = 0) :
    Irreducible (X ^ 3 + C p * X ^ 2 + C q * X + C r : ℚ[X]) ∧
      minpoly ℚ z = X ^ 3 + C p * X ^ 2 + C q * X + C r := by
  have deg : (X ^ 3 + C p * X ^ 2 + C q * X + C r : ℚ[X]).natDegree = 3 := by compute_degree!
  have monic : (X ^ 3 + C p * X ^ 2 + C q * X + C r : ℚ[X]).Monic := by monicity!
  have irr : Irreducible (X ^ 3 + C p * X ^ 2 + C q * X + C r : ℚ[X]) := by
    rw [monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg]; norm_num)
      (by rw [deg])]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => no x ?_
    simpa using (mem_roots'.mp hx).2
  exact ⟨irr, (minpoly.eq_of_irreducible_of_monic irr root monic).symm⟩

/-- The coefficients of the minimal polynomial of an algebraic integer are integers. -/
theorem coeff_integer {L : Type*} [Field L] [Algebra ℚ L] {z : L} (h : IsIntegral ℤ z) (i : ℕ) :
    ∃ n : ℤ, (minpoly ℚ z).coeff i = n := by
  refine ⟨(minpoly ℤ z).coeff i, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h, coeff_map]
  rfl

/-- The claim `m1`. -/
theorem certificate :
    -- there is exactly one real cube root of 2
    (∃! θ : ℝ, θ ^ 3 = 2) ∧
    1 / (1 + √2) = √2 - 1 ∧
    (∀ θ : ℝ, θ ^ 3 = 2 →
      -- the two fractions of the opening
      1 / (1 + θ + θ ^ 2) = θ - 1 ∧
      1 / (1 + θ) = (1 - θ + θ ^ 2) / 3 ∧
      -- `1/(1 + θ)` is not an algebraic integer
      ¬ IsIntegral ℤ (1 / (1 + θ)) ∧
      -- `γ = 1 + θ + θ²`
      (1 + θ + θ ^ 2) ^ 2 = 5 + 4 * θ + 3 * θ ^ 2 ∧
      (1 + θ + θ ^ 2) ^ 3 - 3 * (1 + θ + θ ^ 2) ^ 2 - 3 * (1 + θ + θ ^ 2) - 1 = 0 ∧
      minpoly ℚ (1 + θ + θ ^ 2) = X ^ 3 - 3 * X ^ 2 - 3 * X - 1 ∧
      -- `α = 1 + θ`
      (1 + θ) ^ 2 - 3 * (1 + θ) + 3 = 1 - θ + θ ^ 2 ∧
      (1 + θ) * ((1 + θ) ^ 2 - 3 * (1 + θ) + 3) = 3 ∧
      minpoly ℚ (1 + θ) = X ^ 3 - 3 * X ^ 2 + 3 * X - 3) ∧
    -- the determinant, for `a`, `b`, `c` in any commutative ring
    (∀ {R : Type*} [CommRing R] (a b c : R),
      (!![a, 2 * c, 2 * b; b, a, 2 * c; c, b, a] : Matrix (Fin 3) (Fin 3) R).det =
        a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) := by
  refine ⟨exists_cube_root, ?_, fun θ h => ?_, fun a b c => ?_⟩
  · have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff (by positivity)]
    linear_combination -h2
  · have e1 : (θ - 1) * (1 + θ + θ ^ 2) = 1 := by linear_combination h
    have e2 : (1 - θ + θ ^ 2) / 3 * (1 + θ) = 1 := by linear_combination h / 3
    have ne1 : 1 + θ + θ ^ 2 ≠ 0 := right_ne_zero_of_mul (e1 ▸ one_ne_zero)
    have ne2 : 1 + θ ≠ 0 := right_ne_zero_of_mul (e2 ▸ one_ne_zero)
    have g3 : (1 + θ + θ ^ 2) ^ 3 - 3 * (1 + θ + θ ^ 2) ^ 2 - 3 * (1 + θ + θ ^ 2) - 1 = 0 := by
      linear_combination (θ ^ 3 + 3 * θ ^ 2 + 3 * θ + 3) * h
    have a3 : (1 + θ) * ((1 + θ) ^ 2 - 3 * (1 + θ) + 3) = 3 := by linear_combination h
    refine ⟨?_, ?_, fun whole => ?_, by linear_combination (θ + 2) * h, g3, ?_, by ring, a3, ?_⟩
    · rw [div_eq_iff ne1, e1]
    · rw [div_eq_iff ne2, e2]
    · -- the minimal polynomial of `1/(1 + θ)` is `X³ - X² + X - 1/3`
      have m := (minpoly_cubic (-1) 1 (-1 / 3) (1 / (1 + θ)) (fun x hx => ?_) ?_).2
      · obtain ⟨n, hn⟩ := coeff_integer whole 0
        rw [m] at hn
        simp at hn
        have : (3 * n : ℚ) = -1 := by rw [← hn]; norm_num
        have : 3 * n = -1 := by exact_mod_cast this
        omega
      · have x0 : x ≠ 0 := by rintro rfl; norm_num at hx
        apply no_rational (1 / x - 1)
        field_simp
        linear_combination (-3) * hx
      · simp
        field_simp
        linear_combination (-1) * h
    · have m := (minpoly_cubic (-3) (-3) (-1) (1 + θ + θ ^ 2) (fun x hx => ?_) ?_).2
      · rw [m]
        simp only [map_neg, map_one, map_ofNat]
        ring
      · have x0 : x ≠ 0 := by rintro rfl; norm_num at hx
        apply no_rational (1 / x + 1)
        field_simp
        linear_combination (-1) * hx
      · simp
        linear_combination g3
    · have m := (minpoly_cubic (-3) 3 (-3) (1 + θ) (fun x hx => ?_) ?_).2
      · rw [m]
        simp only [map_neg, map_ofNat]
        ring
      · apply no_rational (x - 1)
        linear_combination hx
      · simp
        linear_combination h
  · rw [Matrix.det_fin_three]
    simp
    ring

end Arche.Developments.WhatOrdinaryIntegersKnow.Claim1
