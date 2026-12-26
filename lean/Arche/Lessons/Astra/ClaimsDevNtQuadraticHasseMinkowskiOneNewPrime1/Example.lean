import Init

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.Example

theorem certificate :
    ∃ x y z u w : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ u ≠ 0 ∨ w ≠ 0) ∧
      3*x^2 + 5*y^2 + 7*z^2 + 1001*u^2 = 2027*w^2 := by
  exact ⟨3, 20, 0, 0, 1, by decide⟩

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.Example
