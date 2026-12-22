import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Check03
abbrev P := Equiv.Perm (Fin 3)
def S : Finset P := {1, Equiv.swap 0 1}
def a : P := Equiv.swap 0 2 * Equiv.swap 0 1
def T : Finset P := {1,a}
def move (U : Finset P) (g : P) := U.image (g * ·)
def counts (U : Finset P) :=
  ((Finset.univ.filter fun g => move U g = U).card, (Finset.univ.image (move U)).card)
theorem certificate : counts S = (2,3) ∧ counts T = (1,6) := by decide
#print axioms certificate
end Arche.Developments.SylowExistenceFullPowerSubgroup.Check03
