import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check10

set_option maxHeartbeats 4000000

open DihedralGroup
abbrev D := DihedralGroup 4
def N : List D := [1, r 1, r 2, r 3]
def M : List D := [1, r 2]
def L : List D := [1, r 2, sr 0, sr 2]
def whole := N ++ [sr 0, sr 1, sr 2, sr 3]

-- Enumerate subsets once, then check subgroup, intersection and full product.
def count (g n : List D) :=
  (g.sublists.filter fun h =>
    h.contains 1 &&
    h.all (fun x => (x == 1 || !(n.contains x)) && h.contains x⁻¹ &&
      h.all fun y => h.contains (x*y)) &&
    g.all (fun x => n.any fun a => h.any fun b => a*b == x)).length

theorem certificate :
    whole.Nodup ∧ (∀ x : D, x ∈ whole) ∧ N.Nodup ∧ L.Nodup ∧
    (∀ x : D, x ∈ M ↔ x ∈ L ∧ x ∈ N) ∧
    count whole N = 4 ∧ count L M = 2 ∧ count N M = 0 ∧ count whole M = 0 := by
  decide +kernel

#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check10
