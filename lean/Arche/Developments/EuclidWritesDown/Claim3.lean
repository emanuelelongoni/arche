import Arche.Lessons.ContinuedFractions.EverySequence
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.EuclidWritesDown.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.digits.euclid.what-euclid-writes-down`.

For digits `s 0, s 1, …` the numbers of the box are `p_k = P s (k + 1)` and `q_k = Q s (k + 1)`, so
that `P s 0 = p₋₁ = 1` and `Q s 0 = q₋₁ = 0`.
-/

open Arche.Lessons.ContinuedFractions.EverySequence (P Q)
open _root_.Matrix

/-- The claim `m3`. The first two parts hold in every field, so for rational and for real
numbers. -/
theorem certificate :
    -- one digit turns u/v into (a u + v)/u
    (∀ (K : Type*) [Field K] (a x u v : K), u ≠ 0 → v ≠ 0 → x = u / v →
      a + 1 / x = (a * u + v) / u) ∧
    -- the matrix of the digit does this to the column u, v
    (∀ (K : Type*) [Field K] (a u v : K), !![a, 1; 1, 0] *ᵥ ![u, v] = ![a * u + v, u]) ∧
    -- the two products
    (!![2, 1; 1, 0] * !![3, 1; 1, 0] = (!![7, 2; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (!![7, 2; 3, 1] * !![7, 1; 1, 0] = (!![51, 7; 22, 3] : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    -- the table for the digits 1, 2, 2, 2, 2, 2; it begins with the numbers with the index -1
    (∀ s : ℕ → ℤ, (List.range 6).map s = [1, 2, 2, 2, 2, 2] →
      (List.range 7).map (P s) = [1, 1, 3, 7, 17, 41, 99] ∧
      (List.range 7).map (Q s) = [0, 1, 2, 5, 12, 29, 70]) := by
  refine ⟨fun K _ a x u v hu hv hx => ?_, fun K _ a u v => ?_, ?_, ?_, fun s hs => ?_⟩
  · rw [hx]
    field_simp
  · ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · decide
  · decide
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hs ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    simp [P, Q, h0, h1, h2, h3, h4, h5]

end Arche.Developments.EuclidWritesDown.Claim3
