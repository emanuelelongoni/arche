import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check01
set_option maxHeartbeats 4000000
open DihedralGroup
abbrev R : DihedralGroup 4 := r 1
abbrev S : DihedralGroup 4 := sr 0
def pair (x : DihedralGroup 4) : Finset (DihedralGroup 4) := {1,x}
def act (g : DihedralGroup 4) := (pair S).image fun x => g*x*g⁻¹
theorem certificate :
    act R = pair (R^2*S) ∧ act (R*S) = pair (R^2*S) ∧ act (R^2) = pair S ∧
    act (R^3*S) = pair (R^2*S) ∧ act S = pair S ∧
    [pair S,pair (R*S),pair (R^2*S),pair (R^3*S)].Nodup := by decide
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check01
