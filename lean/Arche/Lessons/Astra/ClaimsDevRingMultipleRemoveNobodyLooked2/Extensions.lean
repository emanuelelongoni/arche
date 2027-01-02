import Arche.Lessons.Rings.SimpleRoots
import Mathlib.FieldTheory.Perfect

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Extensions

open Polynomial Arche.RootChoices

universe u v

/-- This covers ℚ by characteristic and the fields of two and nine elements
by finiteness. The last field is the rational function field in t over F₂. -/
theorem irreducible_and_multiple :
    (∀ (K : Type u) [Field K], CharZero K ∨ Finite K →
      ∀ (f : K[X]), Irreducible f → ∀ (E : Type v) [Field E] [Algebra K E] (x : E),
        (f.map (algebraMap K E)).rootMultiplicity x ≤ 1) ∧
    (∀ t : Base, t ^ 2 ≠ RatFunc.X) ∧
    Irreducible (X ^ 2 - C RatFunc.X : Base[X]) ∧
    ∃ b : Ω, b ^ 2 = algebraMap Base Ω RatFunc.X ∧
      (X ^ 2 - C RatFunc.X : Base[X]).map (algebraMap Base Ω) = (X - C b) ^ 2 ∧
      ((X ^ 2 - C RatFunc.X : Base[X]).map (algebraMap Base Ω)).rootMultiplicity b = 2 := by
  constructor
  · intro K _ h f hf E _ _ x
    have sep : f.Separable := by
      rcases h with hz | hfin
      · exact hf.separable
      · exact PerfectField.separable_of_irreducible hf
    exact rootMultiplicity_le_one_of_separable sep.map x
  · obtain ⟨irr, b, hb, mult⟩ := Arche.Multiple.double
    exact ⟨noSquare, irr, b, hb, doubleFactor hb, mult⟩

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Extensions
