import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check07

open DihedralGroup
abbrev D := DihedralGroup 4
def N : Finset D := {1, r 2}
def coset (x : D) := N.image (x * ·)
-- sr i denotes s r^i, so r s is sr 3.
def R : Finset D := {1, r 1, r 2, r 3}
def V : Finset D := {1, r 2, sr 0, sr 2}
def W : Finset D := {1, r 2, sr 3, sr 1}

def proj (A : Finset D) := A.image coset

theorem certificate :
    proj {1, sr 0} = {N, coset (sr 0)} ∧
    proj {1, sr 2} = proj {1, sr 0} ∧ proj V = proj {1, sr 0} ∧
    proj {1, sr 3} ≠ proj {1, sr 0} ∧ proj N ≠ proj {1, sr 0} ∧
    proj R ≠ proj {1, sr 0} := by
  decide +kernel

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check07
