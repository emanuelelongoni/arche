import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check01

set_option maxHeartbeats 2000000

abbrev G := ZMod 6
def N : Finset G := {0,3}
def hits (H : Finset G) (g : G) := (H.filter fun h => h - g ∈ N).card
def profile (H : Finset G) := (decide (0 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x - y ∈ H),
    hits H 0, hits H 1, hits H 2)

theorem certificate :
    profile {0,1,2} = (false,1,1,1) ∧
    profile {0,2,4} = (true,1,1,1) ∧
    profile {0,4,5} = (false,1,1,1) ∧
    profile {0,3} = (true,2,0,0) := by decide

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check01
