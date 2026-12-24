import Arche.Lessons.Knots.TwoTrefoils

namespace Arche.Lessons.Knots.TrefoilPolynomial
open TauCeti TauCeti.PDCode TwistedStrands TwoTrefoils

variable {R : Type*} [CommRing R]

/-- The polynomial of a circle without crossings is `1`. -/
theorem X_circle (E : OrientedPDCode 0) (hE : E.crossinglessComponentCount = 1) (a : Rˣ) :
    E.normalizedKauffmanBracket a = 1 := by
  rw [OrientedPDCode.normalizedKauffmanBracket_def, Bracket.circle E.toPDCode hE,
    OrientedPDCode.writhe_def]
  simp

/-- top.knots.trefoil.proof-by-polynomial, step 1: the polynomials are different. Their values at
`A = 2` are. -/
theorem X_trefoil_ne_one {o : Bool} {D : OrientedPDCode 3} (hD : D.toPDCode = code 2 o) :
    D.normalizedKauffmanBracket (Units.mk0 (2 : ℚ) (by norm_num)) ≠ 1 := by
  cases o
  · rw [X_positive hD]
    norm_num
  · rw [X_negative hD]
    norm_num

/-- top.knots.trefoil.proof-by-polynomial. The trefoil, that is, two parallel strands with three
crossings of the same kind and joined ends, is a diagram of a knot in the plane. For both kinds of
crossings and both directions it is not equivalent to a circle without crossings. -/
theorem certificate (o : Bool) :
    (trefoil o).toPDCode.IsPlanar ∧ (trefoil o).toPDCode.componentCount = 1 ∧
    ∀ (D : OrientedPDCode 3) (E : OrientedPDCode 0), D.toPDCode = (trefoil o).toPDCode →
      E.crossinglessComponentCount = 1 → ¬ OrientedPDCode.ReidemeisterEquiv D E := by
  refine ⟨planar o, trefoil_components o, fun D E hD hE h => X_trefoil_ne_one hD ?_⟩
  rw [Jones.invariant h, X_circle E hE]

end Arche.Lessons.Knots.TrefoilPolynomial
