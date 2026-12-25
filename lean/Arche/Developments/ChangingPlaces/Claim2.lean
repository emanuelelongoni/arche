import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.ChangingPlaces.Claim2

open Polynomial Submodule

/-!
Certificate for the claim `m2` of `dev.lin.dimension.size.changing-places`, stated in the section
"Two vectors change places".

The space is `degreeLE ℚ 2`, the polynomials of degree at most 2 with rational coefficients.
-/

/-- The family `b` is a basis of the submodule `W`: it is independent, and what it reaches is
exactly `W`. -/
def IsBasisOf {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] (b : ι → M)
    (W : Submodule R M) : Prop :=
  LinearIndependent R b ∧ span R (Set.range b) = W

/-- A polynomial of degree at most 2 is a combination of `1, x, x^2`. -/
theorem eq_of_mem {p : ℚ[X]} (hp : p ∈ degreeLE ℚ 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  have h : p.natDegree < 3 :=
    Nat.lt_succ_of_le (natDegree_le_iff_degree_le.2 (mem_degreeLE.1 hp))
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' h]
  simp [Finset.sum_range_succ]

theorem basis_old : IsBasisOf (![1, X, X ^ 2] : Fin 3 → ℚ[X]) (degreeLE ℚ 2) := by
  refine ⟨?_, le_antisymm ?_ fun p hp => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g h
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) h
    have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp [Fin.sum_univ_three, coeff_X, coeff_one, coeff_X_pow] at h0 h1 h2
    intro i
    fin_cases i <;> assumption
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    change _ ∈ degreeLE ℚ 2
    rw [mem_degreeLE]
    fin_cases i <;> simp
  · rw [eq_of_mem hp, mem_span_range_iff_exists_fun]
    refine ⟨![p.coeff 0, p.coeff 1, p.coeff 2], ?_⟩
    simp [Fin.sum_univ_three, smul_eq_C_mul]

theorem basis_first : IsBasisOf (![1 + X, X, X ^ 2] : Fin 3 → ℚ[X]) (degreeLE ℚ 2) := by
  refine ⟨?_, le_antisymm ?_ fun p hp => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g h
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) h
    have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp [Fin.sum_univ_three, coeff_X, coeff_one, coeff_X_pow] at h0 h1 h2
    intro i
    fin_cases i
    · exact h0
    · change g 1 = 0; linarith
    · exact h2
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    change _ ∈ degreeLE ℚ 2
    rw [mem_degreeLE]
    fin_cases i <;> simp; compute_degree!
  · rw [eq_of_mem hp, mem_span_range_iff_exists_fun]
    refine ⟨![p.coeff 0, p.coeff 1 - p.coeff 0, p.coeff 2], ?_⟩
    simp [Fin.sum_univ_three, smul_eq_C_mul]
    ring

theorem basis_second : IsBasisOf (![1, 1 + X, X ^ 2] : Fin 3 → ℚ[X]) (degreeLE ℚ 2) := by
  refine ⟨?_, le_antisymm ?_ fun p hp => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g h
    have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
    have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) h
    have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp [Fin.sum_univ_three, coeff_X, coeff_one, coeff_X_pow] at h0 h1 h2
    intro i
    fin_cases i
    · change g 0 = 0; linarith
    · exact h1
    · exact h2
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    change _ ∈ degreeLE ℚ 2
    rw [mem_degreeLE]
    fin_cases i <;> simp; compute_degree!
  · rw [eq_of_mem hp, mem_span_range_iff_exists_fun]
    refine ⟨![p.coeff 0 - p.coeff 1, p.coeff 1, p.coeff 2], ?_⟩
    simp [Fin.sum_univ_three, smul_eq_C_mul]
    ring

/-- The claim `m2`. -/
theorem certificate :
    -- `1, x, x^2` is a basis of the space
    IsBasisOf (![1, X, X ^ 2] : Fin 3 → ℚ[X]) (degreeLE ℚ 2) ∧
    -- `v = 1 + x` can take the place of `1`, and that of `x`
    IsBasisOf (![1 + X, X, X ^ 2] : Fin 3 → ℚ[X]) (degreeLE ℚ 2) ∧
    IsBasisOf (![1, 1 + X, X ^ 2] : Fin 3 → ℚ[X]) (degreeLE ℚ 2) ∧
    -- but not that of `x^2`: the family is not independent, and it does not reach `x^2`
    ¬ IsBasisOf (![1, X, 1 + X] : Fin 3 → ℚ[X]) (degreeLE ℚ 2) ∧
    ¬ LinearIndependent ℚ (![1, X, 1 + X] : Fin 3 → ℚ[X]) ∧
    (X ^ 2 : ℚ[X]) ∉ span ℚ (Set.range (![1, X, 1 + X] : Fin 3 → ℚ[X])) ∧
    -- the integers, with the integers as scalars: 1 is a basis, 2 = 2 * 1 with 2 not 0,
    -- and 2 is not a basis
    IsBasisOf (fun _ : Fin 1 => (1 : ℤ)) (⊤ : Submodule ℤ ℤ) ∧
    ((2 : ℤ) = (2 : ℤ) • (1 : ℤ) ∧ (2 : ℤ) ≠ 0) ∧
    ¬ IsBasisOf (fun _ : Fin 1 => (2 : ℤ)) (⊤ : Submodule ℤ ℤ) := by
  have dep : ¬ LinearIndependent ℚ (![1, X, 1 + X] : Fin 3 → ℚ[X]) := by
    rw [Fintype.linearIndependent_iff]
    intro h
    have := h ![1, 1, -1] (by simp [Fin.sum_univ_three]; ring) 0
    simp at this
  refine ⟨basis_old, basis_first, basis_second, fun h => dep h.1, dep, ?_, ⟨?_, ?_⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [mem_span_range_iff_exists_fun]
    rintro ⟨g, h⟩
    have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp [Fin.sum_univ_three, coeff_X, coeff_one, coeff_X_pow] at h2
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    fin_cases i
    simpa using h
  · rw [eq_top_iff]
    intro n _
    rw [mem_span_range_iff_exists_fun]
    exact ⟨fun _ => n, by simp⟩
  · rintro ⟨-, h⟩
    have h1 : (1 : ℤ) ∈ span ℤ (Set.range fun _ : Fin 1 => (2 : ℤ)) := h ▸ mem_top
    rw [mem_span_range_iff_exists_fun] at h1
    obtain ⟨g, hg⟩ := h1
    simp at hg
    omega

end Arche.Developments.ChangingPlaces.Claim2
