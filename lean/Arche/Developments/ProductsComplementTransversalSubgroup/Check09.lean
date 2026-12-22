import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check09

set_option maxHeartbeats 2000000

open QuaternionGroup
abbrev Q := QuaternionGroup 2
def I : Finset Q := {a 0, a 1, a 2, a 3}
def J : Finset Q := {a 0, xa 0, a 2, xa 2}

abbrev S := Equiv.Perm (Fin 3)
def A : Finset S := {1, finRotate 3, (finRotate 3)⁻¹}

def row {G : Type} [Group G] [DecidableEq G] [Fintype G] (N H : Finset G) :=
  let P := (N ×ˢ H).image (fun p => p.1 * p.2)
  ((N ∩ H).card, P.card, decide (N ∩ H = {1} ∧ P.card = Fintype.card G))

def addRow {G : Type} [AddGroup G] [DecidableEq G] [Fintype G] (N H : Finset G) :=
  let P := (N ×ˢ H).image (fun p => p.1 + p.2)
  ((N ∩ H).card, P.card, decide (N ∩ H = {0} ∧ P.card = Fintype.card G))

theorem certificate :
    row A {1, Equiv.swap 0 1} = (1,6,true) ∧
    addRow (G := ZMod 4) {0,2} {0,2} = (2,2,false) ∧
    row I J = (2,8,false) ∧
    addRow (G := ZMod 12) {0,4,8} {0,6} = (1,6,false) := by
  decide

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check09
