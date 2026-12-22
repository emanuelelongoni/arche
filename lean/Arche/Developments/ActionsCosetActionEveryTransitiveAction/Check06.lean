import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
namespace Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check06
open Equiv
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev S := Perm (Fin 4)
def rows : Fin 4 → Finset S :=
  ![{c[0,1,2,3], c[0,3]*c[1,2]}, {c[0,2]*c[1,3], c[1,3]},
    {1,c[0,2]}, {c[0,3,2,1], c[0,1]*c[2,3]}]
theorem certificate : ∀ i j : Fin 4,
    (∀ g ∈ rows i, g 1 = j) ↔ j = ![2,3,1,0] i := by decide

#print axioms certificate
end Arche.Developments.ActionsCosetActionEveryTransitiveAction.Check06
