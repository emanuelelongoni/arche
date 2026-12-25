import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.FallingRanks.Claim1

open Module

/-!
Certificate for the claim `m1` of `dev.lin.rank.products.falling-ranks`,
stated in the opening and in
"What a map kills in a subspace".

The rank of a matrix is the dimension of the image of `v ↦ A v`; `U.map f` is the image of the
subspace `U` and `⊓` is the intersection.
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

/-- Frobenius's inequality for the rank of a product. -/
theorem frobenius {K m n p q : Type*} [Field K] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix n p K) (C : Matrix p q K) :
    (A * B).rank + (B * C).rank ≤ B.rank + (A * (B * C)).rank := by
  have h1 := rank_mul_add A B
  have h2 := rank_mul_add A (B * C)
  have h3 : finrank K (LinearMap.range (B * C).mulVecLin ⊓ LinearMap.ker A.mulVecLin :
      Submodule K (n → K)) ≤ finrank K
      (LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin : Submodule K (n → K)) := by
    refine Submodule.finrank_mono (inf_le_inf_right _ ?_)
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  omega

/-- A test for the rank `r` of a matrix with entries that are whole numbers, over every field: it
factors through `r` columns and rows, and some product `L * M * R` is the identity matrix with `r`
rows. -/
theorem rank_cast {K : Type*} [Field K] {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (P R : Matrix (Fin n) (Fin r) ℤ) (Q L : Matrix (Fin r) (Fin n) ℤ)
    (h1 : M = P * Q) (h2 : L * M * R = 1) : (M.map (Int.castRingHom K)).rank = r := by
  apply le_antisymm
  · rw [h1, Matrix.map_mul]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans ?_)
    simp
  · have h3 := congrArg (fun X => (X.map (Int.castRingHom K)).rank) h2
    simp only [Matrix.map_mul, Matrix.map_one, map_zero, map_one, Matrix.rank_one,
      Fintype.card_fin] at h3
    calc r = _ := h3.symm
      _ ≤ _ := Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- The matrix that sends `e₁ ↦ e₂ ↦ e₃ ↦ e₄ ↦ 0`. -/
def chain (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]

/-- The matrix that sends `e₁ ↦ e₂ ↦ 0` and keeps `e₃` and `e₄`. -/
def keep (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The ranks of `chain`, of its square and of its cube are 3, 2 and 1, over every field. -/
theorem chain_ranks (K : Type*) [Field K] :
    (chain K).rank = 3 ∧ (chain K ^ 2).rank = 2 ∧ (chain K ^ 3).rank = 1 := by
  have h : chain K = (!![0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] :
      Matrix (Fin 4) (Fin 4) ℤ).map (Int.castRingHom K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chain]
  rw [h, ← Matrix.map_pow, ← Matrix.map_pow]
  exact ⟨rank_cast _ !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1] !![1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 0, 0]
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
      (by decide) (by decide),
    rank_cast _ !![0, 0; 0, 0; 1, 0; 0, 1] !![1, 0; 0, 1; 0, 0; 0, 0]
      !![1, 0, 0, 0; 0, 1, 0, 0] !![0, 0, 1, 0; 0, 0, 0, 1] (by decide) (by decide),
    rank_cast _ !![0; 0; 0; 1] !![1; 0; 0; 0] !![1, 0, 0, 0] !![0, 0, 0, 1]
      (by decide) (by decide)⟩

/-- The ranks of `keep`, of its square and of its cube are 3, 2 and 2, over every field. -/
theorem keep_ranks (K : Type*) [Field K] :
    (keep K).rank = 3 ∧ (keep K ^ 2).rank = 2 ∧ (keep K ^ 3).rank = 2 := by
  have h : keep K = (!![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℤ).map (Int.castRingHom K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [keep]
  rw [h, ← Matrix.map_pow, ← Matrix.map_pow]
  exact ⟨rank_cast _ !![0, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1] !![1, 0, 0; 0, 0, 0; 0, 1, 0; 0, 0, 1]
      !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
      (by decide) (by decide),
    rank_cast _ !![0, 0; 0, 0; 1, 0; 0, 1] !![0, 0; 0, 0; 1, 0; 0, 1]
      !![0, 0, 1, 0; 0, 0, 0, 1] !![0, 0, 1, 0; 0, 0, 0, 1] (by decide) (by decide),
    rank_cast _ !![0, 0; 0, 0; 1, 0; 0, 1] !![0, 0; 0, 0; 1, 0; 0, 1]
      !![0, 0, 1, 0; 0, 0, 0, 1] !![0, 0, 1, 0; 0, 0, 0, 1] (by decide) (by decide)⟩

/-- The claim `m1`, over every field `K`. -/
theorem certificate {K : Type*} [Field K] :
    -- what a linear map loses on a subspace of finite dimension; the spaces may be infinite
    (∀ (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (f : V →ₗ[K] W) (U : Submodule K V) [FiniteDimensional K U],
      (finrank K U : ℤ) - finrank K (U.map f) =
        finrank K (U ⊓ LinearMap.ker f : Submodule K V)) ∧
    -- the ranks 3 and 2 of a square matrix of any size and of its square
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), A.rank = 3 → (A ^ 2).rank = 2 →
      1 ≤ (A ^ 3).rank) ∧
    -- the cube can have the rank 1, and it can have the rank 2
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      A.rank = 3 ∧ (A ^ 2).rank = 2 ∧ (A ^ 3).rank = 1) ∧
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      A.rank = 3 ∧ (A ^ 2).rank = 2 ∧ (A ^ 3).rank = 2) := by
  refine ⟨fun V W _ _ _ _ f U _ => ?_, fun n A h1 h2 => ?_, ⟨4, chain K, chain_ranks K⟩,
    ⟨4, keep K, keep_ranks K⟩⟩
  · have h := finrank_map_add f U
    omega
  · have h := frobenius A A A
    rw [← pow_two, ← pow_succ'] at h
    change _ ≤ _ + (A ^ 3).rank at h
    omega

end Arche.Developments.FallingRanks.Claim1
