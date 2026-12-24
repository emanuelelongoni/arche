import Mathlib

namespace Arche.Lessons.Rank.Minors
open Matrix Module Submodule
variable {K : Type*} [Field K] {m n k : ℕ}

private theorem colRank (A : Matrix (Fin m) (Fin k) K)
    (h : LinearIndependent K A.col) : A.rank = k := by
  rw [← finrank_span_range_col, finrank_span_eq_card h, Fintype.card_fin]

-- Step 1. Restrict a putative dependence to the selected coordinates.
private theorem bound (A : Matrix (Fin m) (Fin n) K)
    (i : Fin k ↪ Fin m) (j : Fin k ↪ Fin n)
    (h : (A.submatrix i j).det ≠ 0) : k ≤ A.rank := by
  have unit := (A.submatrix i j).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)
  have short := Matrix.linearIndependent_col_iff_isUnit.mpr unit
  have full : LinearIndependent K (A.col ∘ j) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K i) short
  have inc : span K (Set.range (A.col ∘ j)) ≤ span K (Set.range A.col) :=
    span_mono (Set.range_comp_subset_range _ _)
  have t := Submodule.finrank_mono inc
  rwa [finrank_span_eq_card full, Fintype.card_fin, finrank_span_range_col] at t

-- Step 2a. Reindex a basis extracted from the column set by its original indices.
private theorem selectCols (A : Matrix (Fin m) (Fin n) K) (h : A.rank = k) :
    ∃ j : Fin k ↪ Fin n, LinearIndependent K (A.col ∘ j) := by
  classical
  obtain ⟨b, sub, hs, hi⟩ := exists_linearIndependent K (Set.range A.col)
  let _ := hi.finite
  let _ := Fintype.ofFinite b
  have size : Fintype.card b = k := by
    rw [← finrank_span_eq_card hi, Subtype.range_coe, hs, finrank_span_range_col, h]
  let e := (Fintype.equivFinOfCardEq size).symm
  choose j hj using fun x : Fin k => sub (e x).property
  have eq : A.col ∘ j = (Subtype.val : b → _) ∘ e := funext hj
  have li : LinearIndependent K (A.col ∘ j) := eq.symm ▸ hi.comp e e.injective
  exact ⟨⟨j, Function.Injective.of_comp li.injective⟩, li⟩

-- Step 2b. Thin the rows of the full-column-rank matrix.
private theorem selectRows (B : Matrix (Fin m) (Fin k) K)
    (h : B.rank = k) :
    ∃ i : Fin k ↪ Fin m, (B.submatrix i id).det ≠ 0 := by
  obtain ⟨i, hi⟩ := selectCols Bᵀ (B.rank_transpose.trans h)
  let D := B.submatrix i id
  have rows : LinearIndependent K Dᵀ.col := hi
  have square : D.rank = k := D.rank_transpose.symm.trans (colRank _ rows)
  have onto : Function.Surjective D.mulVec :=
    mulVec_surjective_iff_rank_eq_card.mpr (by simpa using square)
  have unit := Matrix.mulVec_surjective_iff_isUnit.mp onto
  exact ⟨i, ((D.isUnit_iff_isUnit_det).mp unit).ne_zero⟩

private theorem maximal (A : Matrix (Fin m) (Fin n) K) (h : A.rank = k) :
    ∃ (i : Fin k ↪ Fin m) (j : Fin k ↪ Fin n), (A.submatrix i j).det ≠ 0 := by
  obtain ⟨j,hj⟩ := selectCols A h
  let B := A.submatrix id j
  obtain ⟨i,hi⟩ := selectRows B (colRank B hj)
  exact ⟨i,j,hi⟩

/-- lin.rank.minors.proof. Embeddings specify distinct rows and columns in any order. -/
theorem minors (A : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    (∃ (i : Fin k ↪ Fin m) (j : Fin k ↪ Fin n), (A.submatrix i j).det ≠ 0) ↔
      k ≤ A.rank := by
  constructor
  · rintro ⟨i,j,h⟩
    exact bound A i j h
  · intro hk
    -- Step 3. Take the first k basis columns, then apply Step 2 to that matrix.
    obtain ⟨j,hj⟩ := selectCols A rfl
    let s := (Fin.castLEEmb hk).trans j
    let B := A.submatrix id s
    have independent : LinearIndependent K B.col :=
      hj.comp (Fin.castLEEmb hk) (Fin.castLEEmb hk).injective
    obtain ⟨i,t,h⟩ := maximal B (colRank B independent)
    exact ⟨i,t.trans s,h⟩

/-- lin.rank.minors.proof, the empty determinant convention. -/
theorem emptyMinor (A : Matrix (Fin m) (Fin n) K)
    (i : Fin 0 ↪ Fin m) (j : Fin 0 ↪ Fin n) : (A.submatrix i j).det = 1 :=
  Matrix.det_isEmpty

end Arche.Lessons.Rank.Minors
