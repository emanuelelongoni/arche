import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Error

/-- Propagate a one-step residual bound through positive numerical kernels.
Rows may have mass slightly above one. The index counts backwards from the horizon. -/
theorem accumulate {ι : Type} [Fintype ι]
    (s t : ℕ → ι → ℝ) (w : ℕ → ι → ι → ℝ)
    (base : s 0 = t 0)
    (pos : ∀ n i j, 0 ≤ w n i j)
    (mass : ∀ n i, ∑ j, w n i j ≤ 1.000001)
    (res : ∀ n i, |(s (n+1) i - t (n+1) i) -
        ∑ j, w n i j * (s n j - t n j)| ≤ 0.0000019)
    (n : ℕ) (hn : n ≤ 100) (i : ι) :
    |s n i - t n i| ≤ (n : ℝ) * 0.000002 := by
  induction n generalizing i with
  | zero => simp [base]
  | succ n ih =>
    have h : (n : ℝ) ≤ 100 := by exact_mod_cast Nat.le_of_succ_le hn
    let v := ∑ j, w n i j * (s n j - t n j)
    have hv : |v| ≤ 1.000001 * ((n : ℝ) * 0.000002) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (mass n i)
        (show (0 : ℝ) ≤ (n : ℝ) * 0.000002 by positivity))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (pos n i j)]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn) j) (pos n i j)
    have he := abs_sub_le (s (n+1) i - t (n+1) i) v 0
    simp only [sub_zero] at he
    push_cast
    unfold v at *
    linarith [res n i]

end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Error
