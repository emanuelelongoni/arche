import Arche.Lessons.First.W5Operators.Continuous
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

/-!
# How far a matrix stretches

Certifies `ana.operators.eg-row-sums`. The two lengths on `𝕜ⁿ` are functions, and the norm of a matrix
is the supremum over the unit ball, `Continuous.opNorm`. Mathlib's norms of matrices are not used.
-/

namespace Arche.Lessons.First.W5Operators.RowSums

open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.Continuous

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- `‖x‖_∞`, the largest absolute value of an entry. -/
noncomputable def maxNorm (x : Fin n → 𝕜) : ℝ := ⨆ j, ‖x j‖

/-- `‖x‖₁`, the sum of the absolute values of the entries. -/
noncomputable def sumNorm (x : Fin n → 𝕜) : ℝ := ∑ j, ‖x j‖

/-- The sum of the absolute values in the row `i`. -/
noncomputable def rowSum (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) : ℝ := ∑ j, ‖A i j‖

/-- The sum of the absolute values in the column `j`. -/
noncomputable def colSum (A : Matrix (Fin m) (Fin n) 𝕜) (j : Fin n) : ℝ := ∑ i, ‖A i j‖

theorem le_maxNorm (x : Fin n → 𝕜) (j : Fin n) : ‖x j‖ ≤ maxNorm x :=
  le_ciSup (f := fun j => ‖x j‖) (Set.finite_range _).bddAbove j

theorem maxNorm_le [NeZero n] {x : Fin n → 𝕜} {C : ℝ} (h : ∀ j, ‖x j‖ ≤ C) : maxNorm x ≤ C :=
  ciSup_le h

/-- For `n ≥ 1` the supremum is a maximum. -/
theorem maxNorm_isGreatest [NeZero n] (x : Fin n → 𝕜) :
    IsGreatest (Set.range fun j => ‖x j‖) (maxNorm x) := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖x j‖
  exact ⟨⟨j, le_antisymm (le_maxNorm x j) (maxNorm_le hj)⟩, by rintro _ ⟨i, rfl⟩; exact le_maxNorm x i⟩

theorem maxNorm_isNorm [NeZero n] : IsNorm 𝕜 (maxNorm : (Fin n → 𝕜) → ℝ) := by
  have nonneg : ∀ x : Fin n → 𝕜, 0 ≤ maxNorm x := fun x => (norm_nonneg _).trans (le_maxNorm x 0)
  refine ⟨nonneg, fun x h => funext fun j => ?_, fun t x => ?_, fun x y => ?_⟩
  · exact norm_le_zero_iff.1 (h ▸ le_maxNorm x j)
  · simp only [maxNorm, Pi.smul_apply, smul_eq_mul, norm_mul, Real.mul_iSup_of_nonneg (norm_nonneg t)]
  · exact maxNorm_le fun j => (norm_add_le _ _).trans (add_le_add (le_maxNorm x j) (le_maxNorm y j))

theorem sumNorm_isNorm : IsNorm 𝕜 (sumNorm : (Fin n → 𝕜) → ℝ) := by
  refine ⟨fun x => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x h => funext fun j => ?_,
    fun t x => ?_, fun x y => ?_⟩
  · rw [sumNorm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _] at h
    exact norm_eq_zero.1 (h j (Finset.mem_univ j))
  · simp [sumNorm, Finset.mul_sum]
  · rw [sumNorm, sumNorm, sumNorm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => norm_add_le _ _

/-- `|(Ax)_i| ≤ ∑_j |a_ij| |x_j|`. -/
theorem entry_le (A : Matrix (Fin m) (Fin n) 𝕜) (x : Fin n → 𝕜) (i : Fin m) :
    ‖A.mulVecLin x i‖ ≤ ∑ j, ‖A i j‖ * ‖x j‖ := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)

/-- For every scalar `a` there is `u` with `|u| = 1` and `a u = |a|`. -/
theorem exists_unit (a : 𝕜) : ∃ u : 𝕜, ‖u‖ = 1 ∧ a * u = (‖a‖ : 𝕜) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨1, by simp, by simp⟩
  · have : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    refine ⟨a⁻¹ * (‖a‖ : 𝕜), ?_, by rw [mul_inv_cancel_left₀ ha]⟩
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ this]

/-- The first paragraph: the largest row sum serves. -/
theorem row_serves [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) 𝕜) {i : Fin m}
    (hi : ∀ k, rowSum A k ≤ rowSum A i) :
    Serves maxNorm maxNorm A.mulVecLin (rowSum A i) := by
  refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x => maxNorm_le fun k => ?_⟩
  calc ‖A.mulVecLin x k‖ ≤ ∑ j, ‖A k j‖ * ‖x j‖ := entry_le A x k
    _ ≤ ∑ j, ‖A k j‖ * maxNorm x := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_maxNorm x j) (norm_nonneg _)
    _ = rowSum A k * maxNorm x := by rw [rowSum, Finset.sum_mul]
    _ ≤ rowSum A i * maxNorm x := mul_le_mul_of_nonneg_right (hi k) (maxNorm_isNorm.nonneg x)

/-- The first paragraph, equality: with `|x_j| = 1` and `a_ij x_j = |a_ij|` for the best row `i` we
have `‖x‖_∞ = 1` and `(Ax)_i = ∑_j |a_ij|`. -/
theorem row_reached [NeZero n] (A : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) :
    ∃ x : Fin n → 𝕜, maxNorm x = 1 ∧ A.mulVecLin x i = (rowSum A i : 𝕜) := by
  choose x hx hA using fun j => exists_unit (A i j)
  refine ⟨x, by simp [maxNorm, hx], ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rowSum, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => hA j

/-- For the largest entry as length the norm is the sum of a row with the largest sum. -/
theorem norm_eq_rowSum [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) 𝕜) {i : Fin m}
    (hi : ∀ k, rowSum A k ≤ rowSum A i) : opNorm maxNorm maxNorm A.mulVecLin = rowSum A i := by
  have s := row_serves A hi
  obtain ⟨x, hx, e⟩ := row_reached A i
  refine opNorm_eq maxNorm_isNorm s hx.le (le_antisymm ?_ ?_)
  · simpa [hx] using s.2 x
  · have := le_maxNorm (A.mulVecLin x) i
    rwa [e, RCLike.norm_of_nonneg s.1] at this

/-- The second paragraph: `‖Ax‖₁ ≤ ∑_j |x_j| ∑_i |a_ij|`. -/
theorem sum_le (A : Matrix (Fin m) (Fin n) 𝕜) (x : Fin n → 𝕜) :
    sumNorm (A.mulVecLin x) ≤ ∑ j, ‖x j‖ * colSum A j := by
  calc sumNorm (A.mulVecLin x) ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x j‖ :=
        Finset.sum_le_sum fun i _ => entry_le A x i
    _ = ∑ j, ∑ i, ‖A i j‖ * ‖x j‖ := Finset.sum_comm
    _ = ∑ j, ‖x j‖ * colSum A j := Finset.sum_congr rfl fun j _ => by
        rw [colSum, ← Finset.sum_mul, mul_comm]

/-- The second paragraph, equality: the vector with the single entry `1` in the place `j`. -/
theorem column_reached (A : Matrix (Fin m) (Fin n) 𝕜) (j : Fin n) :
    sumNorm (Pi.single j 1 : Fin n → 𝕜) = 1 ∧
      sumNorm (A.mulVecLin (Pi.single j 1)) = colSum A j := by
  constructor
  · rw [sumNorm, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp)]
    simp
  · simp [sumNorm, colSum]

/-- The second paragraph: the largest column sum serves. -/
theorem col_serves (A : Matrix (Fin m) (Fin n) 𝕜) {j : Fin n}
    (hj : ∀ k, colSum A k ≤ colSum A j) : Serves sumNorm sumNorm A.mulVecLin (colSum A j) := by
  refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x => (sum_le A x).trans ?_⟩
  rw [sumNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hj k) (norm_nonneg _)

/-- For the sum of the entries as length the norm is the sum of a column with the largest sum. -/
theorem norm_eq_colSum (A : Matrix (Fin m) (Fin n) 𝕜) {j : Fin n}
    (hj : ∀ k, colSum A k ≤ colSum A j) : opNorm sumNorm sumNorm A.mulVecLin = colSum A j := by
  obtain ⟨h1, e⟩ := column_reached A j
  exact opNorm_eq sumNorm_isNorm (col_serves A hj) h1.le e

variable (𝕜) in
/-- The matrix of the last paragraph. -/
def oneMatrix : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 2; 3, -4]

variable (𝕜) in
theorem oneMatrix_sums : rowSum (oneMatrix 𝕜) 0 = 3 ∧ rowSum (oneMatrix 𝕜) 1 = 7 ∧
    colSum (oneMatrix 𝕜) 0 = 4 ∧ colSum (oneMatrix 𝕜) 1 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [rowSum, colSum, oneMatrix, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, norm_neg, norm_one,
      RCLike.norm_ofNat] <;> norm_num

/-- Certifies `ana.operators.eg-row-sums`: for `m, n ≥ 1` the matrix is a bounded map for both
lengths, its norm is the largest row sum for the first and the largest column sum for the second,
and for the matrix of the last paragraph these are `7` and `6`. -/
theorem rowSums [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) 𝕜) :
    (Bounded maxNorm maxNorm A.mulVecLin ∧
      IsGreatest (Set.range (rowSum A)) (opNorm maxNorm maxNorm A.mulVecLin)) ∧
    (Bounded sumNorm sumNorm A.mulVecLin ∧
      IsGreatest (Set.range (colSum A)) (opNorm sumNorm sumNorm A.mulVecLin)) ∧
    (opNorm maxNorm maxNorm (oneMatrix 𝕜).mulVecLin = 7 ∧
      opNorm sumNorm sumNorm (oneMatrix 𝕜).mulVecLin = 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max (rowSum A)
    refine ⟨⟨_, row_serves A hi⟩, ?_⟩
    rw [norm_eq_rowSum A hi]
    exact ⟨⟨i, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hi k⟩
  · obtain ⟨j, hj⟩ := Finite.exists_max (colSum A)
    refine ⟨⟨_, col_serves A hj⟩, ?_⟩
    rw [norm_eq_colSum A hj]
    exact ⟨⟨j, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hj k⟩
  · obtain ⟨h0, h1, -, -⟩ := oneMatrix_sums 𝕜
    rw [norm_eq_rowSum (oneMatrix 𝕜) (i := 1), h1]
    intro k; fin_cases k <;> simp [h0, h1]; norm_num
  · obtain ⟨-, -, h0, h1⟩ := oneMatrix_sums 𝕜
    rw [norm_eq_colSum (oneMatrix 𝕜) (j := 1), h1]
    intro k; fin_cases k <;> simp [h0, h1]; norm_num

end Arche.Lessons.First.W5Operators.RowSums
