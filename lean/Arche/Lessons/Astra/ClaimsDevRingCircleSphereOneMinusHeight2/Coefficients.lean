import Arche.Lessons.Next.N1Circle.Sphere

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Coefficients

open Arche.Lessons.Next.N1Circle SphereDegree CircleRings

/-- Extending scalars has opposite effects on the two hypersurfaces.
The unrestricted polynomial ring has unique factorisation over every field. -/
theorem more_coefficients :
    (¬ UniqueFactorizationMonoid (Circ ℝ) ∧ UniqueFactorizationMonoid (Circ ℂ)) ∧
    (UniqueFactorizationMonoid (S ℝ) ∧ ¬ UniqueFactorizationMonoid (S ℂ)) ∧
    (∀ (K : Type*) [Field K], UniqueFactorizationMonoid (MvPolynomial (Fin 3) K)) := by
  obtain ⟨⟨_, sr⟩, ⟨_, cc⟩, ⟨_, cr⟩, ⟨_, sc⟩⟩ := Sphere.sphere
  exact ⟨⟨cr, cc⟩, ⟨sr, sc⟩, fun K _ => inferInstance⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight2.Coefficients
