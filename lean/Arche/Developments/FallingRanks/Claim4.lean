import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace Arche.Developments.FallingRanks.Claim4

open Module

/-!
Certificate for the claim `m4` of `dev.lin.rank.products.falling-ranks`,
stated in the section "A sum".
-/

/-- The rank of a sum is at most the sum of the ranks. -/
theorem rank_add_le {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rw [Matrix.mulVecLin_add]
    exact LinearMap.range_add_le _ _
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A matrix and its negative have the same rank. -/
theorem rank_neg {K m n : Type*} [Field K] [Fintype n] (A : Matrix m n K) :
    (-A).rank = A.rank := by
  have h : LinearMap.range (-A).mulVecLin = LinearMap.range A.mulVecLin := by
    rw [show (-A).mulVecLin = -A.mulVecLin by ext; simp, LinearMap.range_neg]
  rw [← Matrix.finrank_range_mulVecLin, h, Matrix.finrank_range_mulVecLin]

/-- The distance of two matrices: the rank of their difference. -/
noncomputable def dist {K : Type*} [Field K] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) : ℕ :=
  (A - B).rank

/-- The distance is the same in both directions. -/
theorem dist_comm {K : Type*} [Field K] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    dist A B = dist B A := by
  rw [dist, dist, ← rank_neg, neg_sub]

/-- A matrix has at most the rank of another one plus their distance. -/
theorem rank_le_add_dist {K : Type*} [Field K] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    A.rank ≤ B.rank + dist A B := by
  simpa [dist] using rank_add_le B (A - B)

/-- The claim `m4`, over every field `K`. -/
theorem certificate {K : Type*} [Field K] (m n : ℕ) :
    -- the distance is 0 exactly for equal matrices
    (∀ A B : Matrix (Fin m) (Fin n) K, dist A B = 0 ↔ A = B) ∧
    -- it is symmetric
    (∀ A B : Matrix (Fin m) (Fin n) K, dist A B = dist B A) ∧
    -- a detour is never shorter
    (∀ A B C : Matrix (Fin m) (Fin n) K, dist A C ≤ dist A B + dist B C) ∧
    -- two matrices that agree in all places but one have ranks that differ by at most 1
    (∀ (A B : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n),
      (∀ k l, (k, l) ≠ (i, j) → A k l = B k l) → |(A.rank : ℤ) - B.rank| ≤ 1) := by
  refine ⟨fun A B => ?_, dist_comm, fun A B C => ?_, fun A B i j h => ?_⟩
  · rw [dist, ← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
      ← sub_eq_zero (a := A)]
    refine ⟨fun h => Matrix.mulVec_injective (funext fun v => ?_), fun h => by simp [h]⟩
    rw [Matrix.zero_mulVec]
    exact LinearMap.congr_fun h v
  · simpa [dist] using rank_add_le (A - B) (B - C)
  · have hd : dist A B ≤ 1 := by
      have e : A - B = Matrix.vecMulVec (Pi.single i (A i j - B i j)) (Pi.single j 1) := by
        ext k l
        by_cases hk : k = i
        · by_cases hl : l = j
          · subst hk hl
            simp [Matrix.vecMulVec_apply]
          · simp [Matrix.vecMulVec_apply, hl, h k l (by simp [hl])]
        · simp [Matrix.vecMulVec_apply, hk, h k l (by simp [hk])]
      rw [dist, e]
      exact Matrix.rank_vecMulVec_le _ _
    have h1 := rank_le_add_dist A B
    have h2 := rank_le_add_dist B A
    rw [dist_comm B A] at h2
    rw [abs_le]
    omega

end Arche.Developments.FallingRanks.Claim4
