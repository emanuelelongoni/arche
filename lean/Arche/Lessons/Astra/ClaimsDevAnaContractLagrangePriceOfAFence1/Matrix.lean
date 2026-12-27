import Mathlib

open scoped RealInnerProductSpace

namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Matrix

theorem certificate {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm) :
    (∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧
      ∀ y, ‖y‖ = 1 → ⟪A.toEuclideanLin y, y⟫ ≤ ⟪A.toEuclideanLin x, x⟫) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      (∀ y, ‖y‖ = 1 → ⟪A.toEuclideanLin y, y⟫ ≤ ⟪A.toEuclideanLin x, x⟫) →
      A.toEuclideanLin x = ⟪A.toEuclideanLin x, x⟫ • x) := by
  let _ : NeZero n := ⟨by omega⟩
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hT : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    apply Matrix.isSymmetric_toEuclideanLin_iff.2
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  have form (x) : T.reApplyInnerSelf x = ⟪A.toEuclideanLin x, x⟫ := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    rfl
  constructor
  · have ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨x, hx, h⟩ := (isCompact_sphere _ _).exists_isMaxOn ne
      T.reApplyInnerSelf_continuous.continuousOn
    refine ⟨x, by simpa using hx, fun y hy => ?_⟩
    rw [← form, ← form]
    exact h (by simpa using hy)
  · intro x hx h
    have maxim : IsMaxOn T.reApplyInnerSelf (Metric.sphere 0 ‖x‖) x := by
      rw [hx]
      intro y hy
      change T.reApplyInnerSelf y ≤ T.reApplyInnerSelf x
      rw [form, form]
      exact h y (by simpa using hy)
    have eq := hT.eq_smul_self_of_isLocalExtrOn_real (Or.inr maxim.isLocalMaxOn)
    rw [ContinuousLinearMap.rayleighQuotient, hx, one_pow, div_one, form] at eq
    exact eq

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Matrix
