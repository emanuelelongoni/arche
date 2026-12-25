import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TablesForAdding.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.tensors.rank.tables-for-adding`, stated in the opening
and after the guess is recalled.

`Matrix.vecMulVec a b` is the product of the column `a` and the row `b`: its entry in row `i` and
column `j` is `a i * b j`. `Fin n` counts from 0, so its element `i` stands for the number `i + 1`.
-/

/-- The table for adding: `i + j` in row `i` and column `j`, both counted from 1 to 10. -/
def addingTable : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j => ((i : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ)

/-- The table `C` is a sum of `r` products of a column and a row. -/
def IsSumOfProducts {K m n : Type*} [Field K] (C : Matrix m n K) (r : ℕ) : Prop :=
  ∃ (a : Fin r → m → K) (b : Fin r → n → K), C = ∑ k, vecMulVec (a k) (b k)

/-- Every table with `n` rows is a sum of `n` products: one for each row. -/
theorem isSumOfProducts_rows {K κ : Type*} [Field K] {n : ℕ} (C : Matrix (Fin n) κ K) :
    IsSumOfProducts C n := by
  refine ⟨fun k => Pi.single k 1, fun k => C k, ?_⟩
  ext i j
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

/-- The rank of a product of width `r` is at most `r`. -/
theorem rank_mul_le_width {K m n : Type*} [Field K] [Finite n] {r : ℕ}
    (P : Matrix m (Fin r) K) (Q : Matrix (Fin r) n K) : (P * Q).rank ≤ r :=
  (rank_mul_le_left P Q).trans (by simpa using rank_le_card_width P)

/-- A sum of `r` products is a factorisation of width `r`, so its rank is at most `r`. -/
theorem IsSumOfProducts.rank_le {K m n : Type*} [Field K] [Finite n] {C : Matrix m n K} {r : ℕ}
    (h : IsSumOfProducts C r) : C.rank ≤ r := by
  obtain ⟨a, b, h⟩ := h
  have e : C = (Matrix.of fun i k => a k i) * Matrix.of b := by
    rw [h]
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]
  rw [e]
  exact rank_mul_le_width _ _

/-- The claim `m1`. -/
theorem certificate :
    -- the table for adding is a sum of two products of a column and a row
    (∃ a b a' b' : Fin 10 → ℝ, addingTable = vecMulVec a b + vecMulVec a' b') ∧
    -- and is not one such product
    (¬ ∃ a b : Fin 10 → ℝ, addingTable = vecMulVec a b) ∧
    -- the table with 1 on the diagonal and 0 elsewhere is a sum of `n` products and not of fewer
    (∀ (K : Type*) [Field K] (n : ℕ), IsSumOfProducts (1 : Matrix (Fin n) (Fin n) K) n ∧
      ∀ r < n, ¬ IsSumOfProducts (1 : Matrix (Fin n) (Fin n) K) r) ∧
    -- every table with `n` rows, whatever its columns, is a sum of at most `n` products
    (∀ (K κ : Type*) [Field K] (n : ℕ) (C : Matrix (Fin n) κ K),
      ∃ r ≤ n, IsSumOfProducts C r) := by
  refine ⟨⟨fun i => (i : ℕ) + 1, 1, 1, fun j => (j : ℕ) + 1, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    simp [addingTable]
  · rintro ⟨a, b, h⟩
    have H : ∀ i j : Fin 10, ((i : ℕ) + 1 : ℝ) + ((j : ℕ) + 1 : ℝ) = a i * b j :=
      fun i j => congrFun (congrFun h i) j
    have h00 := H 0 0
    have h01 := H 0 1
    have h10 := H 1 0
    have h11 := H 1 1
    norm_num at h00 h01 h10 h11
    have e : (a 0 * b 0) * (a 1 * b 1) = (a 0 * b 1) * (a 1 * b 0) := by ring
    rw [← h00, ← h01, ← h10, ← h11] at e
    norm_num at e
  · intro K _ n
    refine ⟨isSumOfProducts_rows _, fun r hr h => ?_⟩
    have := h.rank_le
    rw [rank_one, Fintype.card_fin] at this
    omega
  · intro K κ _ n C
    exact ⟨n, le_rfl, isSumOfProducts_rows C⟩

end Arche.Developments.TablesForAdding.Claim1
