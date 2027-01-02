import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox1.Span

open Matrix Module

variable {m n l k : Type*} [Fintype n] [Fintype l] [Fintype k] [DecidableEq k]

/-- The sampled columns already span the entire image if no rank was lost. -/
theorem sampled (A : Matrix m n ℝ) (O : Matrix n l ℝ) (h : (A * O).rank = A.rank) :
    Submodule.span ℝ (Set.range (A * O).col) = A.mulVecLin.range := by
  rw [← Matrix.range_mulVecLin]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, h]

variable [Fintype m]

/-- An orthonormal column basis fixes each vector in the image under QQᵀ.
The two stored factors together have rank(A) times (rows + columns) entries. -/
theorem reconstruct (A : Matrix m n ℝ) (Q : Matrix m k ℝ)
    (hQ : Qᵀ * Q = 1) (hs : Submodule.span ℝ (Set.range Q.col) = A.mulVecLin.range) :
    (∀ w ∈ A.mulVecLin.range, (Q * Qᵀ) *ᵥ w = w) ∧
    A = Q * (Qᵀ * A) ∧ A = Q * Qᵀ * A ∧
    Fintype.card k = A.rank ∧
    Fintype.card (m × k) + Fintype.card (k × n) = A.rank * (Fintype.card m + Fintype.card n) := by
  rw [← Matrix.range_mulVecLin] at hs
  have fix : ∀ w ∈ A.mulVecLin.range, (Q * Qᵀ) *ᵥ w = w := by
    rw [← hs]
    rintro _ ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]
  have eq : A = Q * Qᵀ * A := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro v
    rw [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    exact (fix _ ⟨v,rfl⟩).symm
  have hinj : Function.Injective Q.mulVecLin := by
    apply Function.LeftInverse.injective (g := Qᵀ.mulVecLin)
    intro v
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  have card : Fintype.card k = A.rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← hs, LinearMap.finrank_range_of_inj hinj]
    simp
  refine ⟨fix, by rw [← Matrix.mul_assoc]; exact eq, eq, card, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, card]
  ring

/-- Both conclusions of the final exercise, for arbitrary finite matrix shapes. -/
theorem m2 (A : Matrix m n ℝ) (O : Matrix n l ℝ) (h : (A * O).rank = A.rank) :
    Submodule.span ℝ (Set.range (A * O).col) = A.mulVecLin.range ∧
    ∀ Q : Matrix m k ℝ, Qᵀ * Q = 1 →
      Submodule.span ℝ (Set.range Q.col) = A.mulVecLin.range →
      A = Q * Qᵀ * A ∧
      Fintype.card (m × k) + Fintype.card (k × n) = A.rank * (Fintype.card m + Fintype.card n) := by
  refine ⟨sampled A O h, fun Q hQ hs => ?_⟩
  obtain ⟨_, _, heq, _, hc⟩ := reconstruct A Q hQ hs
  exact ⟨heq, hc⟩

end Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox1.Span
