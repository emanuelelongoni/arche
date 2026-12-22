import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check06

set_option maxHeartbeats 2000000

def counts (m : ℕ) : ℕ × ℕ :=
  let lifts := Finset.univ.filter (fun x : Fin 12 => x.val % m = 1)
  (lifts.card, (lifts.filter fun x => m*x.val % 12 = 0).card)

abbrev S := Equiv.Perm (Fin 3)
def oddPerms : Finset S := Finset.univ.filter (fun x => Equiv.Perm.sign x ≠ 1)

theorem certificate :
    counts 4 = (3,1) ∧ counts 6 = (2,0) ∧ counts 3 = (4,1) ∧
    oddPerms.card = 3 ∧ (∀ x ∈ oddPerms, x*x = 1) := by
  repeat' apply And.intro
  all_goals decide

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check06
