import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TwoForOne.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.dimension.equal.two-for-one`,
stated in the opening and in the caption of its picture.

The five values `y_0, ..., y_4` are a function `y` on `Fin 5 = {0, 1, 2, 3, 4}`.
-/

open Polynomial

/-- The places `0, 1, 2, 3, 4` are five different rational numbers. -/
theorem places_injOn :
    Set.InjOn (fun i : Fin 5 => ((i : ℕ) : ℚ)) (Finset.univ : Finset (Fin 5)) := by
  intro i _ j _ h
  exact Fin.ext (Nat.cast_injective h)

/-- "Degree at most 4" says that the degree is smaller than the number of places. -/
theorem degree_lt {p : ℚ[X]} (h : p.natDegree ≤ 4) :
    p.degree < (Finset.univ : Finset (Fin 5)).card := by
  refine lt_of_le_of_lt (natDegree_le_iff_degree_le.1 h) ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast (by norm_num : (4 : ℕ) < 5)

/-- Two polynomials of degree at most 4 with the same five values are equal. -/
theorem unique {p q : ℚ[X]} (hp : p.natDegree ≤ 4) (hq : q.natDegree ≤ 4)
    (h : ∀ i : Fin 5, p.eval ((i : ℕ) : ℚ) = q.eval ((i : ℕ) : ℚ)) : p = q :=
  eq_of_degrees_lt_of_eval_index_eq Finset.univ places_injOn (degree_lt hp) (degree_lt hq)
    fun i _ => h i

/-- The claim `m1`. -/
theorem certificate :
    -- for any five values there is exactly one polynomial of degree at most 4 that has them
    (∀ y : Fin 5 → ℚ,
      ∃! p : ℚ[X], p.natDegree ≤ 4 ∧ ∀ i : Fin 5, p.eval ((i : ℕ) : ℚ) = y i) ∧
    -- a polynomial of degree at most 4 has the values 3, 1, 4, 1, 5 at 0, 1, 2, 3, 4 exactly if
    -- it is `x^4 - 47/6 x^3 + 19 x^2 - 85/6 x + 3`
    (∀ p : ℚ[X], (p.natDegree ≤ 4 ∧ p.eval 0 = 3 ∧ p.eval 1 = 1 ∧ p.eval 2 = 4 ∧
        p.eval 3 = 1 ∧ p.eval 4 = 5) ↔
      p = X ^ 4 - C (47 / 6) * X ^ 3 + C 19 * X ^ 2 - C (85 / 6) * X + C 3) := by
  refine ⟨fun y => ?_, fun p => ?_⟩
  · refine ⟨Lagrange.interpolate Finset.univ (fun i : Fin 5 => ((i : ℕ) : ℚ)) y, ⟨?_, ?_⟩, ?_⟩
    · have h := Lagrange.degree_interpolate_lt (r := y) places_injOn
      simp only [Finset.card_univ, Fintype.card_fin] at h
      by_cases h0 : Lagrange.interpolate Finset.univ (fun i : Fin 5 => ((i : ℕ) : ℚ)) y = 0
      · rw [h0, natDegree_zero]
        exact Nat.zero_le _
      · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).2 h)
    · exact fun i => Lagrange.eval_interpolate_at_node y places_injOn (Finset.mem_univ i)
    · rintro p ⟨hp, hv⟩
      exact Lagrange.eq_interpolate_of_eval_eq y places_injOn (degree_lt hp) fun i _ => hv i
  · have hd : (X ^ 4 - C (47 / 6) * X ^ 3 + C 19 * X ^ 2 - C (85 / 6) * X + C 3 : ℚ[X]).natDegree
        ≤ 4 := by compute_degree
    constructor
    · rintro ⟨hp, h0, h1, h2, h3, h4⟩
      refine unique hp hd fun i => ?_
      fin_cases i <;> simp [h0, h1, h2, h3, h4] <;> norm_num
    · rintro rfl
      refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

end Arche.Developments.TwoForOne.Claim1
