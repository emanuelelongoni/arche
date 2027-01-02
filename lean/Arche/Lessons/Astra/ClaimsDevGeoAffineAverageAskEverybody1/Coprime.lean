import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Coprime

theorem certificate (A : Type*) [AddCommGroup A] [Finite A] (M N : ℕ)
    (card : Nat.card A = M) (h : N.Coprime M) :
    Function.Bijective (fun a : A => N • a) := by
  subst M
  exact h.symm.nsmul_right_bijective

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Coprime
