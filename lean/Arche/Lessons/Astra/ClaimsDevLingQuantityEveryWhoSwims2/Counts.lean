import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Counts

theorem two_ponds :
    IsLeast {d : ℕ | d ≤ 20 ∧ 4 > 20 - d} 17 ∧
    IsLeast {s : ℕ | s ≤ 4 ∧ ¬ 4 - s > 7 - (4 - s)} 1 ∧
    (∀ d : ℕ, d ≤ 20 → (4 > 20 - d ↔ 20 - d ≤ 3)) ∧
    (4 : ℕ) > 7 - 4 ∧ (4 : ℕ) - 1 = 3 ∧ (7 : ℕ) - (4 - 1) = 4 := by
  simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq]
  grind

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Counts
