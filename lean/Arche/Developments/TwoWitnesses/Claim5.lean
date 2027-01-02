import Arche.Lessons.Next.N1Factoring.OddSquares

set_option autoImplicit false

namespace Arche.Developments.TwoWitnesses.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.factoring.degree-patterns.two-witnesses`, stated in the
theorem "It splits modulo every prime" about squares.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring

/-- An element of the form `s ^ 2` is a square. -/
theorem isSquare_of_sq {K : Type*} [Field K] {a : K} : (∃ s : K, s ^ 2 = a) → IsSquare a :=
  fun ⟨s, h⟩ => ⟨s, by rw [← h, sq]⟩

/-- The claim `m5`. The second part is the reason on the page: over every field, `X ^ 4 + 1` is a
product of two polynomials of positive degree only if one of the three elements is a square. -/
theorem certificate :
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      IsSquare (-1 : ZMod p) ∨ IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p)) ∧
    ∀ (K : Type*) [Field K],
      (∃ g h : K[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ X ^ 4 + 1 = g * h) →
        IsSquare (-1 : K) ∨ IsSquare (2 : K) ∨ IsSquare (-2 : K) := by
  refine ⟨fun p hp h2 => ?_, fun K _ h => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact ((OddSquares.everywhere_split.2 p hp).2.2 (hp.odd_of_ne_two h2)).imp isSquare_of_sq
      (Or.imp isSquare_of_sq isSquare_of_sq)
  · exact ((Quartic.one_factors K).1 h).imp isSquare_of_sq (Or.imp isSquare_of_sq isSquare_of_sq)

end Arche.Developments.TwoWitnesses.Claim5
