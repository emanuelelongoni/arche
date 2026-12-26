import Arche.Lessons.Next.N1Factoring.Count

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Quintics

open Polynomial Arche.Lessons.Next.N1Factoring.Count

/-- Only the first quintic is irreducible. The factors shown for the second
are themselves irreducible over the binary field. -/
theorem m1 :
    Irreducible (X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
    (X ^ 5 + X + 1 : (ZMod 2)[X]) = (X ^ 3 + X ^ 2 + 1) * (X ^ 2 + X + 1) ∧
    Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
  ⟨irreducible₂, f₁_eq, cubic, quadratic⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Quintics
