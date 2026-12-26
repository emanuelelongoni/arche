import Arche.Lessons.Next.N1Circle.Cut

namespace Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Cut

open Arche.Lessons.Next.N1Circle

/-- A zero at the circle point parametrised by q suffices. The generator can
even be taken in the original ring of real trigonometric polynomials. -/
theorem oneGenerator {f : Trig} (hf : f ≠ 0) {q : ℝ} (hq : val q f = 0)
    (J : Ideal (Localization.Away f)) :
    ∃ g : Trig, J = Ideal.span {algebraMap Trig (Localization.Away f) g} := by
  obtain ⟨z, hz⟩ := Arche.Lessons.Next.N1Circle.Cut.principal hf hq J
  obtain ⟨⟨g, d⟩, he⟩ := IsLocalization.surj (Submonoid.powers f) z
  refine ⟨g, ?_⟩
  rw [← he, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ d)]
  exact hz

end Arche.Lessons.Astra.ClaimsDevRingCircleCutOnePointRemoved1.Cut
