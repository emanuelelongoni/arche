import Arche.Lessons.Next.N1Circle.Numbers

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Opening
open Arche.Lessons.Next.N1Circle.Numbers Zsqrtd

theorem opening :
    Irreducible (3 : W) ∧ Irreducible (5+2*sqrtd : W) ∧ Irreducible (5-2*sqrtd : W) ∧
    (81 : W) = 3^4 ∧ (81 : W) = (5+2*sqrtd)*(5-2*sqrtd) := by
  obtain ⟨_,_,_,_,_,_,_,e,a,b,c,_⟩ := eightyOne
  exact ⟨a,b,c,by decide,e⟩

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Opening
