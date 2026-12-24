import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace Arche.Developments.HomsKernelWhichSubgroups.Check02

def counts {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (e : B) :=
  ((Finset.univ.filter fun a => f a = e).card, (Finset.univ.image f).card)

set_option maxHeartbeats 1000000 in
theorem certificate :
    counts (fun x : ZMod 10 => 4*x) 0 = (2,5) ∧
    counts (fun x : ZMod 12 => 8*x) 0 = (4,3) ∧
    counts (Equiv.Perm.sign : Equiv.Perm (Fin 3) → ℤˣ) 1 = (3,2) := by
  unfold counts
  decide +kernel

#print axioms certificate
end Arche.Developments.HomsKernelWhichSubgroups.Check02
