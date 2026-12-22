import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod

namespace Arche.Developments.ProductsComplementTransversalSubgroup.Check05

set_option maxHeartbeats 2000000

abbrev G := ZMod 4
def N : Finset G := {0,2}
def hits (H : Finset G) (g : G) := (H.filter fun h => h - g ∈ N).card
def profile (H : Finset G) := (N ∩ H, hits H 0, hits H 1)

theorem certificate :
    profile {0,1} = ({0},1,1) ∧
    profile {0,2} = (N,2,0) ∧
    profile {0,1,3} = ({0},1,2) ∧
    profile {0,1,2} = (N,2,1) ∧
    (3 : G) - 1 ∉ ({0,1,3} : Finset G) := by decide

#print axioms certificate
end Arche.Developments.ProductsComplementTransversalSubgroup.Check05
