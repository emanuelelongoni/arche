import Mathlib

/-! In odd dimension greater than one there is no bilinear rule with `|z(x,y)| = |x||y|`. -/

namespace Arche.Lessons.Next.N5SquareSums.NoOddRule

open Matrix

variable {n : ℕ}

/-- A matrix that keeps the products `Ay · Ay` is orthogonal. -/
lemma orthogonal {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ y, (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ y) : Mᵀ * M = 1 := by
  have pol (y w) : (M *ᵥ y) ⬝ᵥ (M *ᵥ w) = y ⬝ᵥ w := by
    have a := h (y+w)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h] at a
    rw [dotProduct_comm (M *ᵥ w), dotProduct_comm w y] at a
    linarith
  ext i j
  have := pol (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one, mulVec_single_one] at this
  have e : (Mᵀ * M) i j = M.col i ⬝ᵥ M.col j := rfl
  rw [e, this, single_dotProduct, one_mul, Matrix.one_apply, Pi.single_apply]

/-- Step 2. If `y · Sy = 0` for all `y`, then `Sᵀ = -S`. -/
lemma skew {S : Matrix (Fin n) (Fin n) ℝ} (h : ∀ y, y ⬝ᵥ (S *ᵥ y) = 0) : Sᵀ = -S := by
  have pol (y w) : y ⬝ᵥ (S *ᵥ w) + w ⬝ᵥ (S *ᵥ y) = 0 := by
    have a := h (y+w)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h] at a
    linarith
  ext i j
  have := pol (Pi.single i 1) (Pi.single j 1)
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at this
  change S j i = -S i j
  linarith

/-- Step 3. In odd dimension a skew matrix has the determinant `0`. -/
lemma det_skew (hn : Odd n) {S : Matrix (Fin n) (Fin n) ℝ} (h : Sᵀ = -S) : S.det = 0 := by
  have a : S.det = (-1)^n * S.det := by
    conv_lhs => rw [← det_transpose, h, det_neg, Fintype.card_fin]
  rw [hn.neg_one_pow] at a
  linarith

/-- nt.counting-squares.no-odd-rule.proof. For odd `n ≥ 3` there is no bilinear map
`z : ℝⁿ × ℝⁿ → ℝⁿ` with `|z(x,y)| = |x||y|` for all `x`, `y`; the length is the Euclidean one. -/
theorem noOddRule (n : ℕ) (h3 : 3 ≤ n) (hn : Odd n) :
    ¬ ∃ z : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n), ∀ x y, ‖z x y‖ = ‖x‖ * ‖y‖ := by
  rintro ⟨z, hz⟩
  let i₁ : Fin n := ⟨0, by omega⟩
  let i₂ : Fin n := ⟨1, by omega⟩
  have ne : i₁ ≠ i₂ := by simp [i₁, i₂]
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  let e₂ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₂ 1
  have n₁ : ‖e₁‖ = 1 := by simp [e₁]
  have n₂ : ‖e₂‖ = 1 := by simp [e₂]
  have n₁₂ : ‖e₁ + e₂‖^2 = 2 := by
    rw [norm_add_sq_real, n₁, n₂]
    have : inner ℝ e₁ e₂ = 0 := by
      rw [EuclideanSpace.inner_single_left]; simp [e₂, ne]
    rw [this]; norm_num
  -- the matrices of `y ↦ z(e₁,y)` and `y ↦ z(e₂,y)`
  let mat (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => z x (EuclideanSpace.single j 1) i
  have mat_mul (x) (y : Fin n → ℝ) : mat x *ᵥ y = (z x (WithLp.toLp 2 y)).ofLp := by
    have e : WithLp.toLp 2 y = ∑ j, y j • EuclideanSpace.single j (1:ℝ) := by
      ext i; simp [Pi.single_apply]
    rw [e, map_sum]
    ext i
    simp [mat, mulVec, dotProduct, mul_comm]
  have dot (v w : EuclideanSpace ℝ (Fin n)) : v.ofLp ⬝ᵥ w.ofLp = inner ℝ v w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have len (v : EuclideanSpace ℝ (Fin n)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖^2 := by
    rw [dot, real_inner_self_eq_norm_sq]
  set A := mat e₁
  set B := mat e₂
  -- Step 1
  have hA : Aᵀ * A = 1 := orthogonal fun y => by
    rw [mat_mul, len, hz, n₁, one_mul, ← len]
  have hB : Bᵀ * B = 1 := orthogonal fun y => by
    rw [mat_mul, len, hz, n₂, one_mul, ← len]
  have perp (y : Fin n → ℝ) : (A *ᵥ y) ⬝ᵥ (B *ᵥ y) = 0 := by
    rw [mat_mul, mat_mul, dot]
    have a := norm_add_sq_real (z e₁ (WithLp.toLp 2 y)) (z e₂ (WithLp.toLp 2 y))
    rw [← LinearMap.add_apply, ← map_add, hz, hz, hz, n₁, n₂, mul_pow, n₁₂] at a
    linarith
  -- Step 2
  have orth : (Aᵀ * B)ᵀ * (Aᵀ * B) = 1 := by
    have hA' : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc A, hA',
      Matrix.one_mul, hB]
  have sk : (Aᵀ * B)ᵀ = -(Aᵀ * B) := skew fun y => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, perp]
  -- Step 3
  have zero := det_skew hn sk
  have := congrArg det orth
  rw [det_mul, zero, mul_zero, det_one] at this
  exact zero_ne_one this

end Arche.Lessons.Next.N5SquareSums.NoOddRule
