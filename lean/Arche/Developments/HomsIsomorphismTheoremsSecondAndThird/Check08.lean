import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check08
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open DihedralGroup
def normal {G : Type} [Group G] [Fintype G] [DecidableEq G] (A : Finset G) :=
  decide (∀ g : G, ∀ x ∈ A, g * x * g⁻¹ ∈ A)
def tests {G : Type} [Group G] [Fintype G] [DecidableEq G] (N M : Finset G) :=
  (decide (N ⊆ M), normal M, normal N)
def half : Finset (DihedralGroup 6) := {1, r 3}
abbrev C := Multiplicative (ZMod 6)
def a : C := Multiplicative.ofAdd 1

theorem certificate :
    tests half {1,r 3,sr 0,sr 3} = (true,false,true) ∧
    tests {1,a^3} {1,a^2,a^4} = (false,true,true) ∧
    tests half {1,r 1,r 2,r 3,r 4,r 5} = (true,true,true) ∧
    tests ({1,sr 0} : Finset (DihedralGroup 4)) {1,r 2,sr 0,sr 2} =
      (true,true,false) := by decide
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check08
