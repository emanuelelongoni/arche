import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check01

open DihedralGroup
abbrev D := DihedralGroup 4
def R : D := r 1
def S : D := sr 0
def conj (x g : D) := g * x * g⁻¹

def row (x : D) :=
  ((Finset.univ.image (conj x)).card, (Finset.univ.filter fun g => conj x g = x).card)

theorem certificate :
    row 1 = (1,8) ∧ row R = (2,4) ∧ row (R^2) = (1,8) ∧
    row S = (2,4) ∧ row (R*S) = (2,4) := by decide +kernel

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check01
