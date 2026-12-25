import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

namespace Arche.Developments.ThousandRows.Claim3

open Matrix

/-!
Certificate for the claim `m3` of `dev.lin.rank.rows.thousand-rows`, stated in the section
"Three proofs side by side".

`Fin m` and `Fin k` count from 0. `Fin.castLE hk i` is the row `i` of the first `k` rows, read as one
of the `m` rows.
-/

/-- `R` is a matrix with `k` pivots in reduced form: the pivots of the first `k` rows stand in the
columns `p 0 < p 1 < ...`, the column `p i` is 1 in row `i` and 0 elsewhere, and the other rows
are 0. -/
structure Reduced {K : Type*} [Field K] {m n k : ℕ} (R : Matrix (Fin m) (Fin n) K) (hk : k ≤ m)
    (p : Fin k → Fin n) : Prop where
  /-- The pivots move to the right. -/
  strictMono : StrictMono p
  /-- The pivot in row `i` is 1. -/
  pivot : ∀ i, R (Fin.castLE hk i) (p i) = 1
  /-- Elsewhere the column of a pivot is 0. -/
  elsewhere : ∀ i r, r ≠ Fin.castLE hk i → R r (p i) = 0
  /-- The rows after the first `k` are 0. -/
  zero : ∀ r : Fin m, k ≤ (r : ℕ) → ∀ j, R r j = 0

variable {K : Type*} [Field K] {m n k : ℕ}

/-- The rows of a product are combinations of the rows of the second factor. -/
theorem span_mul_le (P : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin m) (Fin n) K) :
    Submodule.span K (Set.range (P * A).row) ≤ Submodule.span K (Set.range A.row) := by
  rw [← range_vecMulLinear, ← range_vecMulLinear]
  rintro _ ⟨y, rfl⟩
  exact ⟨y ᵥ* P, by simp [Matrix.vecMul_vecMul]⟩

/-- An invertible matrix on the left does not change the span of the rows. -/
theorem span_mul {P : Matrix (Fin m) (Fin m) K} (hP : IsUnit P) (A : Matrix (Fin m) (Fin n) K) :
    Submodule.span K (Set.range (P * A).row) = Submodule.span K (Set.range A.row) := by
  refine le_antisymm (span_mul_le P A) ?_
  have h := span_mul_le P⁻¹ (P * A)
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP),
    Matrix.one_mul] at h

/-- An invertible matrix on the left does not change the relations between the columns. -/
theorem mulVec_eq_zero {P : Matrix (Fin m) (Fin m) K} (hP : IsUnit P)
    (A : Matrix (Fin m) (Fin n) K) (v : Fin n → K) : (P * A) *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  rw [← Matrix.mulVec_mulVec]
  constructor
  · intro h
    exact mulVec_injective_iff_isUnit.2 hP (by rw [h, Matrix.mulVec_zero])
  · intro h
    rw [h, Matrix.mulVec_zero]

namespace Reduced

variable {R : Matrix (Fin m) (Fin n) K} {hk : k ≤ m} {p : Fin k → Fin n}

/-- The entries in the columns of the pivots. -/
theorem entry (h : Reduced R hk p) (i l : Fin k) :
    R (Fin.castLE hk l) (p i) = if l = i then 1 else 0 := by
  split_ifs with e
  · rw [e, h.pivot]
  · exact h.elsewhere i _ fun e' => e (Fin.castLE_injective hk e')

/-- The first `k` rows are independent. -/
theorem rows_independent (h : Reduced R hk p) :
    LinearIndependent K fun i : Fin k => R.row (Fin.castLE hk i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg (p i)
  simpa [h.entry] using this

/-- The first `k` rows span the span of all rows. -/
theorem rows_span (h : Reduced R hk p) :
    Submodule.span K (Set.range fun i : Fin k => R.row (Fin.castLE hk i)) =
      Submodule.span K (Set.range R.row) := by
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    by_cases hr : (r : ℕ) < k
    · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
    · have : R.row r = 0 := funext (h.zero r (not_lt.1 hr))
      rw [this]
      exact Submodule.zero_mem _

/-- The columns of the pivots are independent. -/
theorem cols_independent (h : Reduced R hk p) :
    LinearIndependent K fun i : Fin k => R.col (p i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg (Fin.castLE hk i)
  simpa [h.entry] using this

/-- The columns of the pivots span the span of all columns. -/
theorem cols_span (h : Reduced R hk p) :
    Submodule.span K (Set.range fun i : Fin k => R.col (p i)) =
      Submodule.span K (Set.range R.col) := by
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun i => R (Fin.castLE hk i) j, ?_⟩
    ext r
    by_cases hr : (r : ℕ) < k
    · obtain ⟨l, rfl⟩ : ∃ l : Fin k, Fin.castLE hk l = r := ⟨⟨r, hr⟩, rfl⟩
      simp [h.entry]
    · simp [h.zero r (not_lt.1 hr)]

end Reduced

/-- The claim `m3`. -/
theorem certificate {K : Type*} [Field K] {m n : ℕ} :
    -- an invertible `P` changes neither the span of the rows nor the relations between the columns
    (∀ (P : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin m) (Fin n) K), IsUnit P →
      Submodule.span K (Set.range (P * A).row) = Submodule.span K (Set.range A.row) ∧
      ∀ v, (P * A) *ᵥ v = 0 ↔ A *ᵥ v = 0) ∧
    -- in the reduced form with `k` pivots
    (∀ (R : Matrix (Fin m) (Fin n) K) (k : ℕ) (hk : k ≤ m) (p : Fin k → Fin n), Reduced R hk p →
      -- the first `k` rows are a basis of the span of the rows
      (LinearIndependent K (fun i : Fin k => R.row (Fin.castLE hk i)) ∧
        Submodule.span K (Set.range fun i : Fin k => R.row (Fin.castLE hk i)) =
          Submodule.span K (Set.range R.row)) ∧
      -- and the columns with the pivots are a basis of the span of the columns
      (LinearIndependent K (fun i : Fin k => R.col (p i)) ∧
        Submodule.span K (Set.range fun i : Fin k => R.col (p i)) =
          Submodule.span K (Set.range R.col))) :=
  ⟨fun _ A hP => ⟨span_mul hP A, mulVec_eq_zero hP A⟩,
    fun _ _ _ _ h => ⟨⟨h.rows_independent, h.rows_span⟩, h.cols_independent, h.cols_span⟩⟩

end Arche.Developments.ThousandRows.Claim3
