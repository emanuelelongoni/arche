import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.ThousandRows.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.rank.rows.thousand-rows`, stated in the opening and in
the section "How to store a table".

`Fin n` counts from 0, so its element `i` stands for the row, or the column, with the number `i + 1`.
-/

/-- The `n` by `n` table with the entry `(i + j) ^ 2` in row `i` and column `j`, counted from 1. -/
def table (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (((i : ℕ) + 1 : ℚ) + ((j : ℕ) + 1 : ℚ)) ^ 2

/-- The `n` by 3 matrix with the rows `(i ^ 2, 2 i, 1)`, where `i` is counted from 1. -/
def left (n : ℕ) : Matrix (Fin n) (Fin 3) ℚ :=
  Matrix.of fun i => ![((i : ℕ) + 1 : ℚ) ^ 2, 2 * ((i : ℕ) + 1 : ℚ), 1]

/-- The 3 by `n` matrix with the columns `(1, j, j ^ 2)`, where `j` is counted from 1. -/
def right (n : ℕ) : Matrix (Fin 3) (Fin n) ℚ :=
  Matrix.of fun l j => ![1, ((j : ℕ) + 1 : ℚ), ((j : ℕ) + 1 : ℚ) ^ 2] l

/-- The table is the product of the two thin matrices. -/
theorem table_eq (n : ℕ) : table n = left n * right n := by
  ext i j
  simp only [table, left, right, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val]
  ring

/-- The first three columns of the table are independent. -/
theorem independent {n : ℕ} (h : 3 ≤ n) :
    LinearIndependent ℚ fun l : Fin 3 => (table n).col (Fin.castLE h l) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have H : ∀ i : Fin n, g 0 * (((i : ℕ) + 1 : ℚ) + ((0 : ℕ) + 1 : ℚ)) ^ 2 +
      g 1 * (((i : ℕ) + 1 : ℚ) + ((1 : ℕ) + 1 : ℚ)) ^ 2 +
      g 2 * (((i : ℕ) + 1 : ℚ) + ((2 : ℕ) + 1 : ℚ)) ^ 2 = 0 := fun i => congrFun hg i
  have h0 := H ⟨0, by omega⟩
  have h1 := H ⟨1, by omega⟩
  have h2 := H ⟨2, by omega⟩
  norm_num at h0 h1 h2
  intro l
  fin_cases l
  · change g 0 = 0
    linarith
  · change g 1 = 0
    linarith
  · change g 2 = 0
    linarith

/-- The rank of the table is 3. -/
theorem rank_eq {n : ℕ} (h : 3 ≤ n) : (table n).rank = 3 := by
  apply le_antisymm
  · rw [table_eq]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · have h3 := finrank_span_eq_card (independent h)
    rw [Fintype.card_fin] at h3
    rw [← finrank_span_range_col, ← h3]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨l, rfl⟩
    exact ⟨_, rfl⟩

/-- The claim `m1`. -/
theorem certificate :
    -- for every `n ≥ 3`: the product, the three independent columns, and the rank
    (∀ (n : ℕ) (h : 3 ≤ n),
      table n = left n * right n ∧
      LinearIndependent ℚ (fun l : Fin 3 => (table n).col (Fin.castLE h l)) ∧
      (table n).rank = 3) ∧
    -- in particular for the table with a thousand rows and columns
    (table 1000 = left 1000 * right 1000 ∧
      LinearIndependent ℚ
        (fun l : Fin 3 => (table 1000).col (Fin.castLE (by norm_num) l)) ∧
      (table 1000).rank = 3) :=
  ⟨fun n h => ⟨table_eq n, independent h, rank_eq h⟩,
    table_eq 1000, independent (by norm_num), rank_eq (by norm_num)⟩

end Arche.Developments.ThousandRows.Claim1
