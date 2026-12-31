import Arche.Lessons.Next.N3Radicals.SolvableNeighbour
import Arche.Lessons.Next.N3Radicals.UnsolvableNeighbour

/-! Two specialisations over the rationals. A tower starts at ℚ and each step adjoins
an element some positive power of which is already in the preceding field. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rational

open Polynomial IntermediateField Arche.Lessons.Galois.Radicals
open Arche.Lessons.Next.N3Radicals

universe u

/-- At 12 a single tower contains all the roots. At 1 no such tower can even contain
a single root. The two results cited in the reading use the explicit radical expression
and, respectively, Eisenstein after translation and the action of conjugation. -/
theorem specialisations :
    (∃ M : IntermediateField ℚ ℂ, Tower M ∧
      adjoin ℚ ((X^5 - 5*X + 12 : ℚ[X]).rootSet ℂ) ≤ M) ∧
    Irreducible (X^5 - C 5 * X + C 1 : ℚ[X]) ∧
    Nat.card (X^5 - C 5 * X + C 1 : ℚ[X]).Gal = 120 ∧
    ∀ (F : Type u) [Field F] [Algebra ℚ F] (M : IntermediateField ℚ F), Tower M →
      ∀ x ∈ M, x^5 - 5*x + 1 ≠ 0 := by
  obtain ⟨M, hM, h, _⟩ := SolvableNeighbour.main.2.2.1
  exact ⟨⟨M, hM, h⟩, UnsolvableNeighbour.step1, UnsolvableNeighbour.main.2.2⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rational
