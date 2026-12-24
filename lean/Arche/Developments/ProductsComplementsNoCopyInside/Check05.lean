import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ProductsComplementsNoCopyInside.Check05

set_option maxHeartbeats 4000000

open DihedralGroup
abbrev D := DihedralGroup 4
def z : List D := [1, r 2]
def lifts (g : D) := z.map (g * ·)
def exactOrder (g : D) (target : List D) (n : ℕ) :=
  decide (0 < n) && target.contains (g ^ n) &&
    (List.range n).all (fun k => k == 0 || !(target.contains (g ^ k)))

def x := lifts (sr 0)
def y := lifts (r 1 * sr 0)

theorem certificate :
    x.all (fun g => exactOrder g [1] 2) = true ∧
    y.all (fun g => exactOrder g [1] 2) = true ∧
    x.all (fun g => y.all fun h =>
      exactOrder (g*h) [1] 4 && (lifts (r 1)).contains (g*h)) = true ∧
    exactOrder (r 1) z 2 = true := by
  decide +kernel

#print axioms certificate
end Arche.Developments.ProductsComplementsNoCopyInside.Check05
