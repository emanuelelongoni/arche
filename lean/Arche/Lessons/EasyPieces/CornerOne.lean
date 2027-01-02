import Mathlib

/-! Certificate of `grp.linear.transvections-generate/corner-one`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.CornerOne

open Matrix

/-- The given integer matrix, viewed over `ℚ`. -/
def M : Matrix (Fin 2) (Fin 2) ℚ := !![5, 7; 2, 3]

/-- Add `c` times row `j` to row `i`. -/
def addRowMul (A : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) (c : ℚ) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  A.updateRow i (A i + c • A j)

/-- A move of the stated kind: add a multiple of one row to the other. -/
def IsRowAdd (A B : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  (∃ c, B = addRowMul A 0 1 c) ∨ (∃ c, B = addRowMul A 1 0 c)

lemma M00 : M 0 0 = 5 := by simp [M]
lemma M10 : M 1 0 = 2 := by simp [M]
lemma M01 : M 0 1 = 7 := by simp [M]
lemma M11 : M 1 1 = 3 := by simp [M]

lemma det_M : M.det = 1 := by
  simp [M, Matrix.det_fin_two]
  norm_num

/-- Option 0: add `-2` times the second row to the first. Corner becomes `1`. -/
lemma option0_corner : (addRowMul M 0 1 (-2)) 0 0 = 1 := by
  simp [addRowMul, M]
  norm_num

lemma option0_isRowAdd : IsRowAdd M (addRowMul M 0 1 (-2)) :=
  Or.inl ⟨-2, rfl⟩

/-- The general formula `(1 - a) / b` with `a = 5`, `b = 2`. -/
lemma general_formula : ((1 : ℚ) - 5) / 2 = -2 := by norm_num

lemma option0_matches_formula :
    addRowMul M 0 1 (((1 : ℚ) - M 0 0) / M 1 0) = addRowMul M 0 1 (-2) := by
  simp [M00, M10, general_formula]

/-- Option 1: divide the first row by `5`. This is not a row-addition, and it
changes the determinant. -/
def option1 : Matrix (Fin 2) (Fin 2) ℚ :=
  M.updateRow 0 ((1 / 5 : ℚ) • M 0)

lemma option1_row0 : option1 0 = (1 / 5 : ℚ) • M 0 := by
  simp [option1]

lemma option1_not_add_row0 (c : ℚ) : option1 ≠ addRowMul M 0 1 c := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  have h01 := congr_fun (congr_fun h 0) 1
  simp [option1, addRowMul, M] at h00 h01
  have hc : c = -2 := by linarith
  simp [hc] at h01
  norm_num at h01

lemma option1_not_add_row1 (c : ℚ) : option1 ≠ addRowMul M 1 0 c := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [option1, addRowMul, M] at h00

lemma option1_not_rowAdd : ¬ IsRowAdd M option1 := by
  rintro (⟨c, hc⟩ | ⟨c, hc⟩)
  · exact option1_not_add_row0 c hc
  · exact option1_not_add_row1 c hc

lemma option1_det : option1.det = 1 / 5 := by
  simp [option1, M, Matrix.det_fin_two]
  norm_num

lemma option1_changes_det : option1.det ≠ M.det := by
  rw [option1_det, det_M]
  norm_num

/-- Option 2: add `-2/5` times the first row to the second. Clears below the
corner; the corner stays `5`. -/
lemma option2_corner : (addRowMul M 1 0 (-2 / 5)) 0 0 = 5 := by
  simp [addRowMul, M]

lemma option2_clears_below : (addRowMul M 1 0 (-2 / 5)) 1 0 = 0 := by
  simp [addRowMul, M]

lemma option2_corner_ne_one : (addRowMul M 1 0 (-2 / 5)) 0 0 ≠ 1 := by
  rw [option2_corner]
  norm_num

/-- Option 3: add `2` times the second row to the first. Corner becomes `9`. -/
lemma option3_corner : (addRowMul M 0 1 2) 0 0 = 9 := by
  simp [addRowMul, M]; norm_num

lemma option3_corner_ne_one : (addRowMul M 0 1 2) 0 0 ≠ 1 := by
  rw [option3_corner]
  norm_num

/-- Option 0 is the unique listed row-addition that puts `1` in the corner in
one step. Options 1–3 fail, and the general formula yields `-2`. -/
theorem main :
    (addRowMul M 0 1 (-2)) 0 0 = 1 ∧
    IsRowAdd M (addRowMul M 0 1 (-2)) ∧
    ((1 : ℚ) - 5) / 2 = -2 ∧
    ((1 : ℚ) - M 0 0) / M 1 0 = -2 ∧
    ¬ IsRowAdd M option1 ∧
    option1.det ≠ M.det ∧
    (addRowMul M 1 0 (-2 / 5)) 0 0 = 5 ∧
    (addRowMul M 1 0 (-2 / 5)) 1 0 = 0 ∧
    (addRowMul M 1 0 (-2 / 5)) 0 0 ≠ 1 ∧
    (addRowMul M 0 1 2) 0 0 = 9 ∧
    (addRowMul M 0 1 2) 0 0 ≠ 1 := by
  refine ⟨option0_corner, option0_isRowAdd, general_formula, ?_,
    option1_not_rowAdd, option1_changes_det, option2_corner, option2_clears_below,
    option2_corner_ne_one, option3_corner, option3_corner_ne_one⟩
  simp [M00, M10, general_formula]

end Arche.Lessons.EasyPieces.CornerOne
