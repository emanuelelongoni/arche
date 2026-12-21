import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check06

set_option maxHeartbeats 2000000

open QuaternionGroup
abbrev Q := QuaternionGroup 2
def I : Finset Q := {a 0, a 1, a 2, a 3}

def counts {G : Type} [AddGroup G] [DecidableEq G] [Fintype G] (N : Finset G) :=
  let pairs := (Finset.univ.erase (0 : G)).image fun x => ({0,x} : Finset G)
  let complements := pairs.filter fun H =>
    (∀ x ∈ H, ∀ y ∈ H, x-y ∈ H) ∧ N ∩ H = {0} ∧
    ((N ×ˢ H).image (fun p => p.1 + p.2)).card = Fintype.card G
  ((Finset.univ \ N).card, complements.card)

def quaternionCounts :=
  let pairs := (Finset.univ.erase (1 : Q)).image fun x => ({1,x} : Finset Q)
  let complements := pairs.filter fun H =>
    (∀ x ∈ H, ∀ y ∈ H, x*y⁻¹ ∈ H) ∧ I ∩ H = {1} ∧
    ((I ×ˢ H).image (fun p => p.1 * p.2)).card = Fintype.card Q
  ((Finset.univ \ I).card, complements.card)

-- By the product formula a complement at index two has order two.
theorem certificate :
    counts (G := ZMod 8) {0,2,4,6} = (4,0) ∧
    counts (G := ZMod 10) {0,2,4,6,8} = (5,1) ∧
    counts (G := ZMod 2 × ZMod 4) ({0} ×ˢ Finset.univ) = (4,2) ∧
    quaternionCounts = (4,0) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check06
