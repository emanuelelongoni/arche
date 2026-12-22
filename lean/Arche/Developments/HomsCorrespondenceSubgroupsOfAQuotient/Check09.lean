import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset

namespace Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check09

abbrev Z := ZMod 6
def f (x : Z) := 2 * x
def pre (Y : Finset Z) := Finset.univ.filter fun x => f x ∈ Y
def subs : Finset (Finset Z) :=
  Finset.univ.powerset.filter fun A => 0 ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A

set_option maxHeartbeats 1000000 in
theorem certificate :
    (pre {0, 3}).card = 2 ∧ (pre {0, 2, 4}).card = 6 ∧
    subs = {{0}, {0, 3}, {0, 2, 4}, Finset.univ} ∧
    (subs.image pre).card = 2 ∧
    (subs.filter fun A => pre {0} ⊆ A).card = 2 ∧
    (subs.filter fun A => A ⊆ Finset.univ.image f).card = 2 := by
  decide +kernel

#print axioms certificate

end Arche.Developments.HomsCorrespondenceSubgroupsOfAQuotient.Check09
