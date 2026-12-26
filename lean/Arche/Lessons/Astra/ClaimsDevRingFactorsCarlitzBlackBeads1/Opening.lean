import Arche.Lessons.Next.N1Circle.Numbers
import Arche.Lessons.Next.N1Circle.Carlitz

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Opening
open Arche.Lessons.Next.N1Circle.Numbers Zsqrtd

theorem opening :
    Irreducible (3 : W) ∧ Irreducible (5+2*sqrtd : W) ∧ Irreducible (5-2*sqrtd : W) ∧
    (81 : W) = 3^4 ∧ (81 : W) = (5+2*sqrtd)*(5-2*sqrtd) := by
  obtain ⟨_,_,_,_,_,_,_,e,a,b,c,_⟩ := eightyOne
  exact ⟨a,b,c,by decide,e⟩

open Arche.Lessons.Next.N1Circle.Carlitz
#check @classCon
#check @Classes
#check @cls
#check @cls_eq_iff
#check @cls_mul
#check @cls_eq_one_iff
#check @cls_surjective
#check Ideal.mul_left_cancel_iff
#check Ideal.mem_span_singleton_mul
#check IsCyclic.of_orderOf_eq_card
end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Opening
