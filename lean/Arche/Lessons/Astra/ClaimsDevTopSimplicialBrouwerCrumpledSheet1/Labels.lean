import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Labels
theorem certificate {n : ℕ} (x y : Fin (n+1) → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) :
    (∃ i, 0 < x i ∧ y i ≤ x i) ∧ ((∀ i, y i ≤ x i) → y = x) := by
  constructor
  · obtain ⟨j,hj,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sx.trans_ne one_ne_zero)
    by_contra! bad
    have le (i) : x i ≤ y i := by
      by_cases hi : 0 < x i
      · exact (bad i hi).le
      exact (le_of_not_gt hi).trans (hy i)
    have lt := Finset.sum_lt_sum (fun i _ => le i)
      ⟨j,hj,bad j (lt_of_le_of_ne (hx j) h.symm)⟩
    linarith
  · intro le
    funext j
    apply (le j).eq_of_not_lt
    intro h
    have lt := Finset.sum_lt_sum (fun i _ => le i) ⟨j,Finset.mem_univ _,h⟩
    linarith
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Labels
