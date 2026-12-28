import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Shopping

/-- The readings a through e have indices 0 through 4. -/
def price : Fin 5 → ℕ := ![1, 4, 5, 20, 70]

def worth : Fin 5 → ℕ := ![10, 20, 20, 30, 20]

/-- At threshold five only a earns more than five times its price, by exactly five. -/
theorem shopping :
    (∑ i ∈ ({0, 1} : Finset (Fin 5)), price i) = 5 ∧
    (∑ i ∈ ({0, 1} : Finset (Fin 5)), worth i) = 30 ∧
    ∀ s : Finset (Fin 5), (∑ i ∈ s, price i) ≤ 5 → (∑ i ∈ s, worth i) ≤ 30 := by
  refine ⟨by norm_num [price], by norm_num [worth], ?_⟩
  intro s hs
  calc
    ∑ i ∈ s, worth i ≤ ∑ i ∈ s, (5 * price i + if i = 0 then 5 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      fin_cases i <;> norm_num [price, worth]
    _ = 5 * (∑ i ∈ s, price i) + if 0 ∈ s then 5 else 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    _ ≤ 30 := by split <;> omega

end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Shopping
