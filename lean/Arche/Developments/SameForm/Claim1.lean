import Arche.Lessons.Linear.PivotPositions

set_option autoImplicit false

namespace Arche.Developments.SameForm.Claim1

open Arche.Lessons.Linear.PivotPositions (rowSpace)

/-!
Certificate for the claim `m1` of `dev.lin.pivot.unique.same-form`, stated in the pause of the section
"What do the steps not change?".

`rowSpace A` is the set of all combinations of the rows of `A`. Rows are numbered from `0`.
-/

variable {K : Type*} [Field K] {m n : ℕ}

/-- The matrix `A` with one more row `v`, put in at the place `p`. -/
def withRow (A : Matrix (Fin m) (Fin n) K) (p : Fin (m + 1)) (v : Fin n → K) :
    Matrix (Fin (m + 1)) (Fin n) K :=
  Matrix.of (p.insertNth (α := fun _ => Fin n → K) v A)

/-- A further row that is already a combination of the rows does not change the row space. -/
lemma rowSpace_withRow (A : Matrix (Fin m) (Fin n) K) (p : Fin (m + 1)) {v : Fin n → K}
    (hv : v ∈ rowSpace A) : rowSpace (withRow A p v) = rowSpace A := by
  have new (b : Fin n) : withRow A p v p b = v b :=
    congrFun (Fin.insertNth_apply_same (α := fun _ => Fin n → K) p v A) b
  have old (i : Fin m) (b : Fin n) : withRow A p v (p.succAbove i) b = A i b :=
    congrFun (Fin.insertNth_apply_succAbove (α := fun _ => Fin n → K) p v A i) b
  obtain ⟨d, hd⟩ := hv
  ext w
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c p * d i + c (p.succAbove i), fun b => ?_⟩
    rw [hc, Fin.sum_univ_succAbove _ p, new, hd]
    simp only [old, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · rintro ⟨c, hc⟩
    refine ⟨p.insertNth (α := fun _ => K) 0 c, fun b => ?_⟩
    rw [hc, Fin.sum_univ_succAbove _ p]
    simp [old]

/-- The claim `m1`, over every field. -/
theorem certificate {K : Type*} [Field K] :
    -- a row of zeros may be added to any matrix, at any place
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (p : Fin (m + 1)),
      rowSpace (withRow A p 0) = rowSpace A) ∧
    -- any row of any matrix may be repeated, at any place
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (p : Fin (m + 1)) (i : Fin m),
      rowSpace (withRow A p (A i)) = rowSpace A) ∧
    -- so there are matrices with the same number of columns and different numbers of rows that have
    -- the same row space, for instance `(1)`, the column `1, 0` and the column `1, 1`
    (rowSpace (!![1; 0] : Matrix (Fin 2) (Fin 1) K) = rowSpace (!![1] : Matrix (Fin 1) (Fin 1) K) ∧
      rowSpace (!![1; 1] : Matrix (Fin 2) (Fin 1) K) =
        rowSpace (!![1] : Matrix (Fin 1) (Fin 1) K)) := by
  have zero (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (p : Fin (m + 1)) :
      rowSpace (withRow A p 0) = rowSpace A :=
    rowSpace_withRow A p ⟨0, by simp⟩
  have again (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (p : Fin (m + 1)) (i : Fin m) :
      rowSpace (withRow A p (A i)) = rowSpace A :=
    rowSpace_withRow A p ⟨fun a => if a = i then 1 else 0, by simp⟩
  refine ⟨zero, again, ?_, ?_⟩
  · rw [← zero 1 1 !![1] 1]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [← again 1 1 !![1] 1 0]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

end Arche.Developments.SameForm.Claim1
