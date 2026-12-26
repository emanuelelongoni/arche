import Arche.Lessons.Rings.SimpleRoots
import Mathlib.FieldTheory.Perfect

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.Separable

open Polynomial Arche.RootChoices

universe u v

/-- Irreducibles over characteristic-zero fields and finite fields stay free of
multiple roots under every extension. Over F₂(t), X² − t instead acquires a
root of multiplicity exactly two in the algebraic closure. -/
theorem certificate :
    (∀ (K : Type u) [Field K], CharZero K ∨ Finite K →
      ∀ (f : K[X]), Irreducible f → ∀ (E : Type v) [Field E] [Algebra K E] (x : E),
        (f.map (algebraMap K E)).rootMultiplicity x ≤ 1) ∧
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
    exact ⟨irr, b, hb, doubleFactor hb, mult⟩

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.Separable
