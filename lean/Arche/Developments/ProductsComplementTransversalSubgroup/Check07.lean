import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check07

set_option maxHeartbeats 2000000

abbrev S := Equiv.Perm (Fin 3)
def c := finRotate 3
def t : S := Equiv.swap 0 1
def u : S := Equiv.swap 0 2
def v : S := Equiv.swap 1 2
def pairs (g : S) := (Finset.univ : Finset (Fin 3 × Fin 2)).filter
  fun p => c ^ p.1.val * t ^ p.2.val = g

theorem certificate :
    pairs 1 = {(0,0)} ∧ pairs c = {(1,0)} ∧ pairs t = {(0,1)} ∧
    pairs u = {(1,1)} ∧ pairs v = {(2,1)} ∧ pairs (u*v) = {(2,0)} ∧
    c * c^2 = 1 ∧ c^2 ≠ 1 ∧ t*t = 1 := by
  exact ⟨by decide, by decide, by decide, by decide⟩

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check07
