import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.ThousandRows.Claim4

open Matrix

/-!
Certificate for the claim `m4` of `dev.lin.rank.rows.thousand-rows`, from the problem
"A few rows and a few columns".

The chosen rows are given by a list `ρ` of `r` row numbers and the chosen columns by a list `γ` of
`r` column numbers, in any order.
-/

variable {K : Type*} [Field K] {m n r : ℕ}

/-- The matrix of the chosen rows. -/
def rowsOf (A : Matrix (Fin m) (Fin n) K) (ρ : Fin r → Fin m) : Matrix (Fin r) (Fin n) K :=
  Matrix.of fun i j => A (ρ i) j

/-- The matrix of the chosen columns. -/
def colsOf (A : Matrix (Fin m) (Fin n) K) (γ : Fin r → Fin n) : Matrix (Fin m) (Fin r) K :=
  Matrix.of fun i j => A i (γ j)

/-- The matrix of the entries where the chosen rows and columns cross. -/
def cross (A : Matrix (Fin m) (Fin n) K) (ρ : Fin r → Fin m) (γ : Fin r → Fin n) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => A (ρ i) (γ j)

/-- If `r` is the rank, then all rows are combinations of `r` independent rows. -/
theorem exists_factor {A : Matrix (Fin m) (Fin n) K} (hA : A.rank = r) {ρ : Fin r → Fin m}
    (hρ : LinearIndependent K (rowsOf A ρ).row) :
    ∃ X : Matrix (Fin m) (Fin r) K, A = X * rowsOf A ρ := by
  have hle : Submodule.span K (Set.range (rowsOf A ρ).row) ≤
      Submodule.span K (Set.range A.row) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨ρ i, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_eq_card hρ, finrank_span_range_row, hA, Fintype.card_fin])
  have hx : ∀ i, ∃ x : Fin r → K, ∑ l, x l • (rowsOf A ρ).row l = A.row i := fun i => by
    rw [← Submodule.mem_span_range_iff_exists_fun, heq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose X hX using hx
  refine ⟨Matrix.of X, ?_⟩
  ext i j
  have := congrFun (hX i) j
  simpa [Matrix.mul_apply] using this.symm

/-- The crossing is invertible, and the chosen rows and columns determine the table. -/
theorem crossing {A : Matrix (Fin m) (Fin n) K} (hA : A.rank = r) {ρ : Fin r → Fin m}
    {γ : Fin r → Fin n} (hρ : LinearIndependent K (rowsOf A ρ).row)
    (hγ : LinearIndependent K (colsOf A γ).col) :
    IsUnit (cross A ρ γ) ∧ A = colsOf A γ * (cross A ρ γ)⁻¹ * rowsOf A ρ := by
  obtain ⟨X, hX⟩ := exists_factor hA hρ
  have hS : colsOf A γ = X * cross A ρ γ := by
    ext i j
    exact congrFun (congrFun hX i) (γ j)
  have hU : IsUnit (cross A ρ γ) := by
    rw [← mulVec_injective_iff_isUnit]
    intro v w h
    refine Matrix.mulVec_injective_iff.2 hγ ?_
    change colsOf A γ *ᵥ v = colsOf A γ *ᵥ w
    change cross A ρ γ *ᵥ v = cross A ρ γ *ᵥ w at h
    rw [hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  refine ⟨hU, ?_⟩
  rw [hS, Matrix.mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 hU)]
  exact hX

/-- The completed table. -/
def completed : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 2, 0, 4; 1, 3, 1, 2; 2, 5, 1, 6; 0, 1, 1, -2]

/-- Two independent rows of a table with the known first two rows. -/
theorem rows_independent {T : Matrix (Fin 4) (Fin 4) ℚ} (h00 : T 0 0 = 1) (h01 : T 0 1 = 2)
    (h10 : T 1 0 = 1) (h11 : T 1 1 = 3) :
    LinearIndependent ℚ (rowsOf T ![0, 1]).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp [Fin.sum_univ_two, rowsOf, h00, h01, h10, h11] at h0 h1
  intro l
  fin_cases l
  · change g 0 = 0
    linarith
  · change g 1 = 0
    linarith

/-- The completed table has rank 2. -/
theorem rank_completed : completed.rank = 2 := by
  apply le_antisymm
  · have h : completed =
        !![(1 : ℚ), 0; 0, 1; 1, 1; -1, 1] * !![(1 : ℚ), 2, 0, 4; 1, 3, 1, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [completed, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · have hi : LinearIndependent ℚ (rowsOf completed ![0, 1]).row :=
      rows_independent rfl rfl rfl rfl
    have h2 := finrank_span_eq_card hi
    rw [Fintype.card_fin] at h2
    rw [← finrank_span_range_row]
    refine h2.symm.le.trans ?_
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨![0, 1] i, rfl⟩

/-- A table of rank 2 with the known entries is the completed table. -/
theorem eq_completed {T : Matrix (Fin 4) (Fin 4) ℚ} (hT : T.rank = 2)
    (h0 : T 0 = ![1, 2, 0, 4]) (h1 : T 1 = ![1, 3, 1, 2])
    (h20 : T 2 0 = 2) (h21 : T 2 1 = 5) (h30 : T 3 0 = 0) (h31 : T 3 1 = 1) :
    T = completed := by
  have e0 : ∀ j, T 0 j = ![1, 2, 0, 4] j := fun j => congrFun h0 j
  have e1 : ∀ j, T 1 j = ![1, 3, 1, 2] j := fun j => congrFun h1 j
  obtain ⟨X, hX⟩ := exists_factor hT
    (rows_independent (by simp [e0]) (by simp [e0]) (by simp [e1]) (by simp [e1]))
  have key : ∀ i j, T i j = X i 0 * ![1, 2, 0, 4] j + X i 1 * ![1, 3, 1, 2] j := fun i j => by
    have := congrFun (congrFun hX i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at this
    rw [this, ← e0, ← e1]
    rfl
  have a0 := key 2 0
  have a1 := key 2 1
  have a2 := key 2 2
  have a3 := key 2 3
  have b0 := key 3 0
  have b1 := key 3 1
  have b2 := key 3 2
  have b3 := key 3 3
  simp only [Matrix.cons_val, h20, h21, h30, h31] at a0 a1 a2 a3 b0 b1 b2 b3
  have h22 : T 2 2 = 1 := by linarith
  have h23 : T 2 3 = 6 := by linarith
  have h32 : T 3 2 = 1 := by linarith
  have h33 : T 3 3 = -2 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [completed, e0, e1, h20, h21, h22, h23, h30, h31, h32, h33]

/-- The claim `m4`. -/
theorem certificate :
    -- for every matrix `A` of rank `r`, `r` independent rows and `r` independent columns:
    -- the crossing `U` is invertible, and `A = S U⁻¹ R`
    (∀ {K : Type*} [Field K] {m n r : ℕ} (A : Matrix (Fin m) (Fin n) K) (ρ : Fin r → Fin m)
      (γ : Fin r → Fin n), A.rank = r → LinearIndependent K (rowsOf A ρ).row →
      LinearIndependent K (colsOf A γ).col →
      IsUnit (cross A ρ γ) ∧ A = colsOf A γ * (cross A ρ γ)⁻¹ * rowsOf A ρ) ∧
    -- a table with the known entries has rank 2 exactly if the missing entries are 1, 6 and 1, -2
    (∀ a b c d : ℚ,
      (!![1, 2, 0, 4; 1, 3, 1, 2; 2, 5, a, b; 0, 1, c, d] : Matrix (Fin 4) (Fin 4) ℚ).rank = 2 ↔
        a = 1 ∧ b = 6 ∧ c = 1 ∧ d = -2) := by
  refine ⟨fun A ρ γ hA hρ hγ => crossing hA hρ hγ, fun a b c d => ⟨fun h => ?_, ?_⟩⟩
  · have e := eq_completed h rfl rfl rfl rfl rfl rfl
    exact ⟨congrFun (congrFun e 2) 2, congrFun (congrFun e 2) 3, congrFun (congrFun e 3) 2,
      congrFun (congrFun e 3) 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact rank_completed

end Arche.Developments.ThousandRows.Claim4
