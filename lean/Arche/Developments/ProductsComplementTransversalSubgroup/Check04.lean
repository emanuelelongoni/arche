import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check04

set_option maxHeartbeats 2000000

abbrev G := ZMod 12
def N : Finset G := {0,4,8}
def hits (H : Finset G) (g : G) := (H.filter fun h => h - g ∈ N).card
def profile (H : Finset G) := (decide (0 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H),
    (N ×ˢ H).image (fun p => p.1 + p.2), N ∩ H, hits H 0, hits H 1, hits H 2, hits H 3)

set_option synthInstance.maxSize 2048 in
theorem certificate :
    profile {0,6} = (true,{0,2,4,6,8,10},{0},1,0,1,0) ∧
    profile Finset.univ = (true,Finset.univ,N,3,3,3,3) ∧
    profile {0,3,6,9} = (true,Finset.univ,{0},1,1,1,1) ∧
    profile {0,2,4,6,8,10} = (true,{0,2,4,6,8,10},N,3,0,3,0) := by decide

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check04
