import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace Arche.Developments.FallingRanks.Claim3

open Module

/-!
Certificate for the claim `m3` of `dev.lin.rank.products.falling-ranks`,
stated in the section "Two factors".

The image of `B` is the range of `v ↦ B v`, and the kernel of `A` that of `v ↦ A v`.
-/

/-- A linear map loses on a subspace `U` of finite dimension the dimension of `U ⊓ ker f`. -/
theorem finrank_map_add {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) (U : Submodule K V) [FiniteDimensional K U] :
    finrank K (U.map f) + finrank K (U ⊓ LinearMap.ker f : Submodule K V) = finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  have hk : (LinearMap.ker (f.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker f := by
    ext x
    simp [and_comm]
  rw [LinearMap.range_domRestrict] at h
  rw [← hk, Submodule.finrank_map_subtype_eq]
  exact h

/-- What `A` kills in the image of `B`: `rank (A * B)` and `dim (im B ⊓ ker A)` add up to
`rank B`. -/
theorem rank_mul_add {K m n p : Type*} [Field K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix n p K) :
    (A * B).rank + finrank K
      (LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule K (n → K)) =
      B.rank := by
  rw [← Matrix.finrank_range_mulVecLin B, ← Matrix.finrank_range_mulVecLin (A * B),
    ← finrank_map_add A.mulVecLin (LinearMap.range B.mulVecLin), ← LinearMap.range_comp,
    ← Matrix.mulVecLin_mul]

/-- The claim `m3`, over every field `K`. -/
theorem certificate {K : Type*} [Field K] :
    -- what `A` kills in the image of `B`
    (∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K),
      (B.rank : ℤ) - (A * B).rank = finrank K
        (LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule K (Fin n → K))) ∧
    -- equality in Sylvester's inequality
    (∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K),
      (A.rank : ℤ) + B.rank - n = (A * B).rank ↔
        LinearMap.ker A.mulVecLin ≤ LinearMap.range B.mulVecLin) ∧
    -- two square matrices with the product 0
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) K), A * B = 0 → A.rank + B.rank ≤ n) := by
  refine ⟨fun m n p A B => ?_, fun m n p A B => ?_, fun n A B h => ?_⟩
  · have h := rank_mul_add A B
    omega
  · have h := rank_mul_add A B
    have hA : A.rank + finrank K (LinearMap.ker A.mulVecLin) = n := by
      have := A.mulVecLin.finrank_range_add_finrank_ker
      rwa [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at this
    rw [← inf_eq_right]
    constructor
    · intro e
      exact Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    · intro e
      rw [e] at h
      omega
  · simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero h

end Arche.Developments.FallingRanks.Claim3
