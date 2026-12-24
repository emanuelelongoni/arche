import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check03

open Equiv
abbrev P := Perm (Fin 3)
def H : Finset P := {1, swap 0 1}
def a : P := swap 0 2
def L (g : P) := H.image (g * ·)
def R := H.image (· * a)
def S := (L a ×ˢ L a).image (fun p => p.1 * p.2)

set_option maxHeartbeats 1500000 in
theorem certificate :
    L a = {a, (swap 0 1 * swap 1 2 : P)} ∧ R = {a, (swap 1 2 * swap 0 1 : P)} ∧ L a ≠ R ∧
    a*a = 1 ∧ a*(swap 0 1 * swap 1 2 : P) = swap 0 1 ∧ (swap 0 1 * swap 1 2 : P)*a = swap 1 2 ∧
    ((swap 0 1 * swap 1 2 : P) : P)*(swap 0 1 * swap 1 2 : P) = (swap 1 2 * swap 0 1 : P) ∧
    S = {1, swap 0 1, swap 1 2, (swap 1 2 * swap 0 1 : P)} ∧ S.card = 4 ∧
    ∀ g, (L g).card = 2 ∧ S ≠ L g := by
  decide

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check03
