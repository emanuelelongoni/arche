import Arche.Lessons.Places.OnePlace

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime2.Solvable

/-- Which equations admit a nonzero integer tuple, in the order of the five choices. -/
theorem certificate :
    (∃ x y z u w : ℤ, (x,y,z,u,w) ≠ (0,0,0,0,0) ∧
      x^2 + y^2 + z^2 + u^2 = 7*w^2) ∧
    (¬ ∃ x y z w : ℤ, (x,y,z,w) ≠ (0,0,0,0) ∧
      x^2 + y^2 + z^2 = 7*w^2) ∧
    (¬ ∃ x y z u w : ℤ, (x,y,z,u,w) ≠ (0,0,0,0,0) ∧
      x^2 + 3*y^2 + 5*z^2 + 7*u^2 + 11*w^2 = 0) ∧
    (∃ x y z u w : ℤ, (x,y,z,u,w) ≠ (0,0,0,0,0) ∧
      2*x^2 + 3*y^2 + 5*z^2 = 7*u^2 + 11*w^2) ∧
    (∃ x y z w : ℤ, (x,y,z,w) ≠ (0,0,0,0) ∧
      x^2 + y^2 = 3*z^2 + 6*w^2) := by
  refine ⟨⟨2,1,1,1,1,by decide,by norm_num⟩, ?_, ?_,
    ⟨1,0,1,1,0,by decide,by norm_num⟩, ⟨3,0,1,1,by decide,by norm_num⟩⟩
  · rintro ⟨x,y,z,w,ne,h⟩
    -- The modulo-eight obstruction over ℚ₂ rules out integer solutions as well.
    apply Arche.Lessons.Places.OnePlace.secondTwo
    refine ⟨x,y,z,w,?_,by exact_mod_cast h⟩
    simpa using ne
  · rintro ⟨x,y,z,u,w,ne,h⟩
    apply ne
    simp only [Prod.mk.injEq]
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    have hu := sq_nonneg u
    have hw := sq_nonneg w
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply sq_eq_zero_iff.mp <;> linarith

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime2.Solvable
