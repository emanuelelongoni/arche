import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Bound
open scoped RealInnerProductSpace
noncomputable section

theorem certificate {n r : ℕ} (X : Matrix (Fin n) (Fin (r+1)) ℝ)
    (hX : ∀ i j, |X i j| ≤ 1) (a : EuclideanSpace ℝ (Fin n))
    (ha : ⟪a, WithLp.toLp 2 (X.col 0)⟫ = 1) :
    1 / Real.sqrt n ≤ ‖a‖ := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X.col 0)
  have hx : ‖x‖ ≤ Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hX i 0)
      _ = n := by simp
  have h : 1 ≤ ‖a‖ * Real.sqrt n := ha.symm.le.trans
    ((real_inner_le_norm a x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  have hp : 0 < Real.sqrt n := pos_of_mul_pos_right (zero_lt_one.trans_le h) (norm_nonneg _)
  exact (div_le_iff₀ hp).mpr h

end
end Arche.Lessons.Astra.ClaimsStraightLine1.Bound
