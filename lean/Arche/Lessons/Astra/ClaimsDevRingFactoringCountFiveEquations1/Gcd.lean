import Arche.Lessons.Next.N1Factoring.Count

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Gcd

open Polynomial Arche.Lessons.Next.N1Factoring.Count

/-- Monic representatives of the two greatest common divisors. -/
theorem m4 :
    let f : (ZMod 2)[X] := X ^ 5 + X + 1
    let h : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X
    normalize (EuclideanDomain.gcd f h) = X ^ 3 + X ^ 2 + 1 ∧
    normalize (EuclideanDomain.gcd f (h+1)) = X ^ 2 + X + 1 :=
  gcds₁

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations1.Gcd
