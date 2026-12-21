import Mathlib.Data.Fintype.Basic

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check09

set_option maxHeartbeats 2000000

abbrev idem (k : Fin 6) := ∀ x, k*(k*x) = k*x
abbrev pair (k d e : Fin 6) := idem k ∧ ∀ x : Fin 6,
  (k*x = 0 ↔ x.val % d.val = 0) ∧ ((∃ y, k*y = x) ↔ x.val % e.val = 0)

-- Divisor zero denotes the singleton {0}, since n % 0 = n.
theorem certificate :
    (pair 3 2 3) ∧ ¬ (pair 3 3 2) ∧ ¬ (¬ idem 3) ∧ ¬ (pair 3 0 1) ∧
    ¬ (pair 4 2 3) ∧ (pair 4 3 2) ∧ ¬ (¬ idem 4) ∧ ¬ (pair 4 0 1) ∧
    ¬ (pair 2 2 3) ∧ ¬ (pair 2 3 2) ∧ (¬ idem 2) ∧ ¬ (pair 2 0 1) ∧
    ¬ (pair 5 2 3) ∧ ¬ (pair 5 3 2) ∧ (¬ idem 5) ∧ ¬ (pair 5 0 1) ∧
    (∀ x : Fin 6, (2*x = 0 ↔ x.val % 3 = 0) ∧
      ((∃ y, 2*y = x) ↔ x.val % 2 = 0)) ∧
    (∀ x : Fin 6, (5*x = 0 ↔ x = 0) ∧ ∃ y, 5*y = x) := by
  repeat' apply And.intro
  all_goals decide

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check09
