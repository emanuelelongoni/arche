import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check05

abbrev V := ZMod 2 × ZMod 2
def P : List V := [(0,0),(1,0)]
def H : List V := [(0,0),(0,1)]
def cosets := [P, P.map ((fun x => (0,1) + x) : V → V)]
def fixed := cosets.filter fun C => H.all fun h => C.all fun x => C.contains (h+x)

theorem certificate :
    (∀ v : V, (P.map (v + ·)).toFinset ∈ cosets.map List.toFinset) ∧
    (cosets.map List.toFinset).Nodup ∧
    cosets.length = 2 ∧ fixed.length = 0 ∧ 2 ∣ cosets.length ∧
    fixed.length % 2 = cosets.length % 2 ∧ fixed.length ≠ 1 ∧ fixed.length ≠ 2 := by
  decide
#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check05
