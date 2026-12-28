import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Gibbs

open Real

theorem m4 {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    0 ≤ ∑ i, q i * log (q i / p i) ∧
    ((∑ i, q i * log (q i / p i)) = 0 ↔ q = p) := by
  have cmp (i) : q i - p i ≤ q i * log (q i / p i) := by
    have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hp i) (hq i))) (hq i).le
    rw [mul_sub, mul_div_cancel₀ _ (hq i).ne', mul_one, log_div (hp i).ne' (hq i).ne'] at e
    rw [log_div (hq i).ne' (hp i).ne']
    linarith
  have z : ∑ i, (q i - p i) = 0 := by rw [Finset.sum_sub_distrib, sp, sq, sub_self]
  refine ⟨z ▸ Finset.sum_le_sum (fun i _ => cmp i), ?_, ?_⟩
  · intro eq
    funext i
    by_contra ne
    have lt := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (hp i) (hq i))
      (fun h => ne (by simpa using ((div_eq_one_iff_eq (hq i).ne').mp h).symm))) (hq i)
    rw [mul_sub, mul_div_cancel₀ _ (hq i).ne', mul_one, log_div (hp i).ne' (hq i).ne'] at lt
    have all := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => cmp j)
      ⟨i, Finset.mem_univ _, by rw [log_div (hq i).ne' (hp i).ne']; linarith⟩
    linarith
  · rintro rfl
    simp [fun i => (hq i).ne']

end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean1.Gibbs
