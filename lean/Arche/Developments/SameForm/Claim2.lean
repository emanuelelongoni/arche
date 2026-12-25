import Arche.Lessons.Linear.UniqueByPivots

set_option autoImplicit false

namespace Arche.Developments.SameForm.Claim2

open Arche.Pivots (Leads Reduced)
open Arche.Lessons.Linear.PivotPositions (rowSpace pivots occurs)
open Arche.Lessons.Linear.UniqueByPivots
  (PivotList exists_pivotList range_eq entry coefficient firstRows)

/-!
Certificate for the claim `m2` of `dev.lin.pivot.unique.same-form`, stated in the section
"Find the rows in the space".

`Reduced R` says that `R` is a reduced matrix, `pivots R` is the set of its pivot columns and `rowSpace R`
the set of all combinations of its rows. `PivotList R h p` says that `p 0 < p 1 < ⋯` are `r` columns,
that the row `i` has its pivot in the column `p i` for `i < r`, and that all later rows are zero. Rows and
columns are numbered from `0`; `Fin.castLE h i` is the number `i < r`, read as the number of a row.
-/

/-- The claim `m2`. -/
theorem certificate {K : Type*} [Field K] {m n : ℕ} (R : Matrix (Fin m) (Fin n) K)
    (hR : Reduced R) :
    -- the pivot columns can be listed as `p 0 < p 1 < ⋯`, with the pivots in the first `r` rows
    (∃ (r : ℕ) (h : r ≤ m) (p : Fin r → Fin n), PivotList R h p) ∧
    -- and for each such list:
    ∀ (r : ℕ) (h : r ≤ m) (p : Fin r → Fin n), PivotList R h p →
      -- its members are all the pivot columns, and the first `r` rows are the nonzero rows
      Set.range p = pivots R ∧
      (∀ i : Fin m, R i ≠ 0 ↔ (i : ℕ) < r) ∧
      -- the combination with the coefficients `c` has the entry `c k` in the column `p k`
      (∀ (c : Fin r → K) (k : Fin r), (∑ i, c i • R (Fin.castLE h i)) (p k) = c k) ∧
      -- the row `i` is the only vector of the row space with a `1` in the column `p i` and a `0` in the
      -- other pivot columns
      (∀ (i : Fin r) (v : Fin n → K),
        (v ∈ rowSpace R ∧ v (p i) = 1 ∧ ∀ k, k ≠ i → v (p k) = 0) ↔ v = R (Fin.castLE h i)) := by
  refine ⟨exists_pivotList hR, fun r h p L => ⟨range_eq L, fun i => ⟨fun nz => ?_, fun lt z => ?_⟩,
    fun c k => coefficient L (c := c) (fun b => by simp [Finset.sum_apply]) k,
    fun i v => ⟨?_, ?_⟩⟩⟩
  · by_contra big
    exact nz (funext (L.rest i (not_lt.mp big)))
  · exact (occurs (L.leads ⟨i, lt⟩)).2.1 (congrFun z _)
  · rintro ⟨hv, one, zero⟩
    obtain ⟨c, sum⟩ := firstRows L hv
    have value (k : Fin r) : c k = if k = i then 1 else 0 := by
      rw [← coefficient L sum k]
      split_ifs with e
      · rw [e, one]
      · exact zero k e
    funext b
    rw [sum]
    simp [value]
  · rintro rfl
    exact ⟨(occurs (L.leads i)).1, by simp [entry L], fun k hk => by simp [entry L, hk.symm]⟩

end Arche.Developments.SameForm.Claim2
