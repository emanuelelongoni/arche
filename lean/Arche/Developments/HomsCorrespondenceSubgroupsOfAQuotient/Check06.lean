import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check06

open DihedralGroup
abbrev D := DihedralGroup 4
def N : Finset D := {1, r 2}
def coset (x : D) := N.image (x * ·)
-- sr i denotes s r^i, so r s is sr 3.
def R : Finset D := {1, r 1, r 2, r 3}
def V : Finset D := {1, r 2, sr 0, sr 2}
def W : Finset D := {1, r 2, sr 3, sr 1}

def rows : List (Finset (Finset D)) :=
  [{N}, {N, coset (r 1)}, {N, coset (sr 0)}, {N, coset (sr 3)},
    {N, coset (r 1), coset (sr 0), coset (sr 3)}]
def options : List (Finset D) :=
  [{1}, N, {1, sr 0}, R, V, W, {1, sr 3}, Finset.univ]
def pull (S : Finset (Finset D)) := Finset.univ.filter fun x => coset x ∈ S

set_option maxHeartbeats 1500000 in
theorem certificate :
    coset (r 1) = {r 1, r 3} ∧ coset (sr 0) = {sr 0, sr 2} ∧
    coset (sr 3) = {sr 3, sr 1} ∧
    rows.map pull = [N, R, V, W, Finset.univ] ∧ options.Nodup ∧
    (∀ A ∈ [N, R, V, W, (Finset.univ : Finset D)], 1 ∈ A ∧
      ∀ x ∈ A, ∀ y ∈ A, x * y⁻¹ ∈ A) := by
  decide +kernel

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check06
