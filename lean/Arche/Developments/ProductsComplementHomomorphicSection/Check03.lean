import Mathlib.Data.Fintype.Basic

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check03

set_option maxHeartbeats 2000000

theorem certificate : ∀ x : Fin 6,
    ((x.val % 2 = 0 ∧ x.val % 3 = 0) ↔ x = 0) ∧
    ((x.val % 2 = 0 ∧ x.val % 3 = 1) ↔ x = 4) ∧
    ((x.val % 2 = 0 ∧ x.val % 3 = 2) ↔ x = 2) ∧
    ((x.val % 3 = 0 ∧ x.val % 2 = 0) ↔ x = 0) ∧
    ((x.val % 3 = 0 ∧ x.val % 2 = 1) ↔ x = 3) := by decide

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check03
