import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace Arche.Developments.FallingRanks.Claim6

open Module

/-!
Certificate for the claim `m6` of `dev.lin.rank.products.falling-ranks`, stated in the problem
"A matrix equal to its square".
-/

/-- The claim `m6`, over every field `K` and for every size `n`. -/
theorem certificate {K : Type*} [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    -- the two numbers decide
    (A ^ 2 = A ↔ A.rank + (1 - A).rank = n) ∧
    -- such a matrix keeps every vector of its image
    (A ^ 2 = A → ∀ v ∈ LinearMap.range A.mulVecLin, A.mulVec v = v) := by
  have hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.range (1 - A).mulVecLin = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup.2
      ⟨A.mulVec v, ⟨v, rfl⟩, (1 - A).mulVec v, ⟨v, rfl⟩, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range (1 - A).mulVecLin)
  rw [hsup, finrank_top, Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin] at hdim
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have h0 : A * (1 - A) = 0 := by rw [mul_sub, mul_one, ← pow_two, h, sub_self]
    have h1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero h0
    rw [Fintype.card_fin] at h1
    omega
  · have hinf : LinearMap.range A.mulVecLin ⊓ LinearMap.range (1 - A).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have h0 : A * (1 - A) = 0 := by
      refine Matrix.mulVec_injective (funext fun v => ?_)
      rw [Matrix.zero_mulVec, ← Submodule.mem_bot K, ← hinf]
      refine ⟨⟨(1 - A).mulVec v, ?_⟩, ⟨A.mulVec v, ?_⟩⟩
      · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_sub, sub_mul, mul_one, one_mul]
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    rw [pow_two, ← h0]
  · rintro h _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_two, h]

end Arche.Developments.FallingRanks.Claim6
