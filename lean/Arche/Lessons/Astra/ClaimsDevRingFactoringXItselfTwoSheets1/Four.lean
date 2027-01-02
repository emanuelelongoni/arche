import Arche.Lessons.Next.N1Factoring.XItself

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Four

open Polynomial Arche.Lessons.Next.N1Factoring.XItself

theorem certificate :
    (X + 2 : (ZMod 4)[X])^2 = X^2 ∧ (1 + 2*X : (ZMod 4)[X])^2 = 1 ∧
    Irreducible (X : (ZMod 4)[X]) ∧ Irreducible (X+2 : (ZMod 4)[X]) ∧
    ¬ Associated (X+2 : (ZMod 4)[X]) X := by
  obtain ⟨hx,_,hs,hi,hu⟩ := x_itself.{0}.2.2
  have four : (4 : (ZMod 4)[X]) = 0 := by
    rw [← map_ofNat C 4, show (OfNat.ofNat 4 : ZMod 4) = 0 by decide, C_0]
  exact ⟨by simpa only [pow_two] using hs.symm,
    by linear_combination (X + X^2) * four, hx, hi, hu⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringXItselfTwoSheets1.Four
