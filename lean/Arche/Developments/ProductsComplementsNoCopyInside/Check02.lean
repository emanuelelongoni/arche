import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Developments.ProductsComplementsNoCopyInside.Check02

set_option maxHeartbeats 4000000

open DihedralGroup QuaternionGroup
-- Least positive power landing in N, and minimum of the two first returns to 1.
def firstReturn {G : Type} [Group G] [DecidableEq G] (x : G) (N : List G) (k : ℕ) :=
  decide (0 < k) && N.contains (x ^ k) &&
    (List.range k).all (fun i => i == 0 || !(N.contains (x ^ i)))

def row {G : Type} [Group G] [DecidableEq G] (z x y : G) (q u v m : ℕ) :=
  x * z == y && firstReturn x [1,z] q && firstReturn x [1] u &&
    firstReturn y [1] v && min u v == m

abbrev c4 := @Multiplicative.ofAdd (ZMod 4)
abbrev c6 := @Multiplicative.ofAdd (ZMod 6)

theorem certificate :
    row (c4 2) (c4 1) (c4 3) 2 4 4 4 = true ∧
    row (a 2 : QuaternionGroup 2) (a 1) (a 3) 2 4 4 4 = true ∧
    row (c6 3) (c6 1) (c6 4) 3 6 3 3 = true ∧
    row (r 2 : DihedralGroup 4) (r 1) (r 3) 2 4 4 4 = true ∧
    row (r 2 : DihedralGroup 4) (sr 0) (sr 2) 2 2 2 2 = true := by
  decide +kernel

#print axioms certificate
end Arche.Developments.ProductsComplementsNoCopyInside.Check02
