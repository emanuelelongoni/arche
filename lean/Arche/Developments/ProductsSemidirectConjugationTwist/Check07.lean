import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check07

open QuaternionGroup

abbrev Q := QuaternionGroup 2
def i : Q := a 1
def j : Q := xa 0

def powers (x : Q) : Finset Q :=
  (Finset.univ : Finset (Fin 4)).image fun n => x ^ n.val

def pairs := (powers i) ×ˢ (powers j)
def μ (p : Q × Q) := p.1 * p.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem certificate :
    i ^ 4 = 1 ∧ j ^ 4 = 1 ∧ (powers i).card = 4 ∧ (powers j).card = 4 ∧
    pairs.card = 16 ∧ (pairs.image μ).card = 8 ∧
    (pairs.filter fun p => μ p = 1).card = 2 ∧
    (pairs.filter fun p => μ p = i*j).card = 2 := by decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check07
