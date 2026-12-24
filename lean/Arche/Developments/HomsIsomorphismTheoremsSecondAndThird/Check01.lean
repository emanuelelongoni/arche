import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check01
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open DihedralGroup
abbrev D := DihedralGroup 6
def N : Finset D := {1, r 3}
def coset (x : D) := N.image (x * ·)
def row (H : Finset D) : ℕ × ℕ × ℕ :=
  ((H.filter fun x => coset x = coset 1).card,
   (Finset.univ.filter fun x : D => coset x ∈ H.image coset).card,
   (H.image coset).card)

def pullback (H : Finset D) : Bool :=
  decide ((Finset.univ.filter fun x : D => coset x ∈ H.image coset) = H.biUnion coset ∧
    (H.filter fun x => coset x = coset 1) = H ∩ N)

theorem certificate :
    (∀ g : D, ∀ x ∈ N, g*x*g⁻¹ ∈ N) ∧
    pullback {1,sr 0} = true ∧ pullback {1,r 1,r 2,r 3,r 4,r 5} = true ∧
    pullback {1,r 2,r 4} = true ∧ pullback {1,r 3,sr 0,sr 3} = true ∧
    row {1, sr 0} = (1,4,2) ∧
    row {1, r 1, r 2, r 3, r 4, r 5} = (2,6,3) ∧
    row {1, r 2, r 4} = (1,6,3) ∧
    row {1, r 3, sr 0, sr 3} = (2,4,2) := by decide
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check01
