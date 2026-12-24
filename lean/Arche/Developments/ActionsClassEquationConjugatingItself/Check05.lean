import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check05

open DihedralGroup
abbrev D := DihedralGroup 4
def R : D := r 1
def S : D := sr 0
def conj (x g : D) := g * x * g⁻¹

def row (H : Finset D) :=
  ((H.filter fun x => ∃ g, conj x g ∉ H).card,
   (H.filter fun x => ∀ g, conj x g = x).card)

theorem certificate :
    row {1,R,R^2,R^3} = (0,2) ∧ row {1,R^2,S,R^2*S} = (0,2) ∧
    row {1,R^2} = (0,2) ∧ row {1,S} = (1,1) := by decide +kernel

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check05
