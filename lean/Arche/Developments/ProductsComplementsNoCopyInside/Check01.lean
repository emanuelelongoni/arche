import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ProductsComplementsNoCopyInside.Check01

set_option maxHeartbeats 4000000

abbrev S := Equiv.Perm (Fin 3)
def a : S := Equiv.swap 0 1
def b : S := Equiv.swap 1 2
def c : S := Equiv.swap 0 2

-- Each transversal is uniquely indexed by the ordered pair of its two choices.
def counts {G : Type} [Group G] [DecidableEq G] (even odd : List G) :=
  let pairs := even.product odd
  (pairs.length, (pairs.filter fun p =>
    let h := [p.1, p.2]
    h.contains 1 && h.all fun x => h.contains x⁻¹ && h.all fun y => h.contains (x*y)).length)

abbrev m := @Multiplicative.ofAdd (ZMod 4)

theorem certificate :
    [1, a*b, b*a, a, b, c].Nodup ∧
    (∀ x : S, x ∈ [1, a*b, b*a, a, b, c]) ∧
    [m 0, m 2, m 1, m 3].Nodup ∧
    (∀ x : Multiplicative (ZMod 4), x ∈ [m 0, m 2, m 1, m 3]) ∧
    counts [1, a*b, b*a] [a,b,c] = (9,3) ∧
    counts [m 0, m 2] [m 1, m 3] = (4,0) := by
  decide +kernel

#print axioms certificate
end Arche.Developments.ProductsComplementsNoCopyInside.Check01
