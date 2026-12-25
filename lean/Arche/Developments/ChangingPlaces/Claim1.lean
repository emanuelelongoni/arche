import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.ChangingPlaces.Claim1

open Polynomial Submodule

/-!
Certificate for the claim `m1` of `dev.lin.dimension.size.changing-places`, stated in the opening
and in the pause on equations.

The space is `degreeLE ℚ 2`, the polynomials of degree at most 2 with rational coefficients, as a
subspace of all polynomials.
-/

/-- The three polynomials `1 + x`, `x + x^2`, `1 + x^2`. -/
noncomputable def three : Fin 3 → ℚ[X] := ![1 + X, X + X ^ 2, 1 + X ^ 2]

theorem independent_three : LinearIndependent ℚ three := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
  have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) h
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) h
  simp [three, Fin.sum_univ_three, coeff_X, coeff_one, coeff_X_pow] at h0 h1 h2
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith
  · change g 2 = 0; linarith

theorem three_mem (i : Fin 3) : three i ∈ degreeLE ℚ 2 := by
  rw [mem_degreeLE]
  fin_cases i <;> simp only [three] <;> simp <;> compute_degree!

/-- A polynomial of degree at most 2 is a combination of `1, x, x^2`. -/
theorem eq_of_mem {p : ℚ[X]} (hp : p ∈ degreeLE ℚ 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  have h : p.natDegree < 3 :=
    Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 hp))
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' h]
  simp [Finset.sum_range_succ]

theorem span_three : span ℚ (Set.range three) = degreeLE ℚ 2 := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact three_mem i
  · intro p hp
    rw [eq_of_mem hp, mem_span_range_iff_exists_fun]
    set a := p.coeff 0
    set b := p.coeff 1
    set c := p.coeff 2
    refine ⟨![(a + b - c) / 2, (b + c - a) / 2, (a + c - b) / 2], ?_⟩
    ext n
    rcases n with _ | _ | _ | n <;>
      simp [three, Fin.sum_univ_three, coeff_X, coeff_one, coeff_X_pow, coeff_C] <;> ring

/-- The claim `m1`. -/
theorem certificate :
    -- the three polynomials are independent, and what they reach is the whole space
    LinearIndependent ℚ three ∧ span ℚ (Set.range three) = degreeLE ℚ 2 ∧
    -- their sum
    ((1 + X) + (X + X ^ 2) + (1 + X ^ 2) : ℚ[X]) = 2 * (1 + X + X ^ 2) ∧
    -- the fourth polynomial as a combination
    (7 - 3 * X + 2 * X ^ 2 : ℚ[X]) = (1 + X) - 4 * (X + X ^ 2) + 6 * (1 + X ^ 2) ∧
    -- no four elements of the space are independent
    (∀ u : Fin 4 → degreeLE ℚ 2, ¬ LinearIndependent ℚ u) := by
  refine ⟨independent_three, span_three, by ring, by ring, fun u hu => ?_⟩
  have hfin : Module.Finite ℚ (degreeLE ℚ 2) := by
    rw [← span_three]
    exact Module.Finite.span_of_finite ℚ (Set.finite_range three)
  have h := hu.fintype_card_le_finrank
  have h3 : Module.finrank ℚ (degreeLE ℚ 2) = 3 := by
    rw [← span_three, finrank_span_eq_card independent_three, Fintype.card_fin]
  rw [h3, Fintype.card_fin] at h
  omega

end Arche.Developments.ChangingPlaces.Claim1
