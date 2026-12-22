import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check02
abbrev V := ZMod 2 × ZMod 2

-- Write V additively. The two pairs of cosets are the fibres of snd and fst.
def counts (x : V) (p : V → ZMod 2) :=
  ((Finset.univ : Finset (ZMod 2)).filter fun i =>
    ∀ y : V, p y = i → p (x + y) = i).card

def row (x : V) := (counts x Prod.snd, counts x Prod.fst)

theorem certificate :
    (∀ i : ZMod 2, ∃ y : V, y.1 = i ∧ y.2 = i) ∧
    (∀ x y : V, (x.2 = y.2 ↔ x - y = 0 ∨ x - y = (1,0)) ∧
      (x.1 = y.1 ↔ x - y = 0 ∨ x - y = (0,1))) ∧
    row 0 = (2,2) ∧ row (1,0) = (2,0) ∧ row (0,1) = (0,2) ∧ row (1,1) = (0,0) := by
  decide
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check02
