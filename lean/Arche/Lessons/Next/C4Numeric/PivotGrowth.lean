import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
`x.lin.numeric.growth.solution`: with a largest pivot, each step of the elimination at most doubles
the largest absolute value.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.PivotGrowth

open Finset

variable {n : ℕ}

/-- One step of the elimination without rounding: `R` is the set of the rows not yet used, `p ∈ R`
is the pivot row and `q` the column. From every other row of `R` one subtracts
`l = a_iq / a_pq` times the pivot row. -/
noncomputable def elim (A : Matrix (Fin n) (Fin n) ℝ) (R : Finset (Fin n)) (p q : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ R ∧ i ≠ p then A i j - A i q / A p q * A p j else A i j

/-- The pivot is not `0` and is an entry of its column with the largest absolute value among the
rows not yet used. -/
def ColumnPivot (A : Matrix (Fin n) (Fin n) ℝ) (R : Finset (Fin n)) (p q : Fin n) : Prop :=
  p ∈ R ∧ A p q ≠ 0 ∧ ∀ i ∈ R, |A i q| ≤ |A p q|

/-- The pivot is not `0` and has the largest absolute value in the whole remaining matrix, with the
rows `R` and the columns `C`. -/
def FullPivot (A : Matrix (Fin n) (Fin n) ℝ) (R C : Finset (Fin n)) (p q : Fin n) : Prop :=
  p ∈ R ∧ q ∈ C ∧ A p q ≠ 0 ∧ ∀ i ∈ R, ∀ j ∈ C, |A i j| ≤ |A p q|

/-- `Run A k B R`: after `k` steps of the elimination, for the first `k` columns, `A` has become
`B`, and `R` is the set of the rows not yet used. A step whose pivot would be `0` is left out. -/
inductive Run (A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ → Finset (Fin n) → Prop
  | start : Run A 0 A univ
  | step {B : Matrix (Fin n) (Fin n) ℝ} {R : Finset (Fin n)} (p q : Fin n) :
      Run A q B R → ColumnPivot B R p q → Run A (q + 1) (elim B R p q) (R.erase p)
  | skip {B : Matrix (Fin n) (Fin n) ℝ} {R : Finset (Fin n)} (q : Fin n) :
      Run A q B R → (∀ i ∈ R, B i q = 0) → Run A (q + 1) B R

/-- Step 1: the multiplier is at most `1` in absolute value, so entries of absolute value at most
`K` become entries of absolute value at most `2K`. -/
theorem elim_le {A : Matrix (Fin n) (Fin n) ℝ} {R : Finset (Fin n)} {p q : Fin n} {K : ℝ}
    (hp : ColumnPivot A R p q) (hA : ∀ i j, |A i j| ≤ K) (i j : Fin n) :
    |elim A R p q i j| ≤ 2 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hA i j)
  unfold elim
  split_ifs with h
  · have hl : |A i q / A p q| ≤ 1 := by
      rw [abs_div]
      exact div_le_one_of_le₀ (hp.2.2 i h.1) (abs_nonneg _)
    calc |A i j - A i q / A p q * A p j| ≤ |A i j| + |A i q / A p q * A p j| := abs_sub _ _
      _ = |A i j| + |A i q / A p q| * |A p j| := by rw [abs_mul]
      _ ≤ K + 1 * K := by gcongr; exacts [hA i j, hA p j]
      _ = 2 * K := by ring
  · linarith [hA i j]

/-- Step 1: the pivot row does not change. -/
theorem elim_pivot_row (A : Matrix (Fin n) (Fin n) ℝ) (R : Finset (Fin n)) (p q j : Fin n) :
    elim A R p q p j = A p j := by simp [elim]

/-- If one row is left, the step changes nothing. -/
theorem elim_single (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : elim A {p} p q = A := by
  ext i j
  simp only [elim, mem_singleton]
  exact ite_eq_right fun h => h.2 h.1

/-- Part (a): after `k` steps all entries have absolute values at most `2 ^ k M`. -/
theorem growth_le {A B : Matrix (Fin n) (Fin n) ℝ} {R : Finset (Fin n)} {k : ℕ} {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) (h : Run A k B R) : ∀ i j, |B i j| ≤ 2 ^ k * M := by
  induction h with
  | start => simpa using hA
  | step p q _ hp ih =>
    intro i j
    rw [pow_succ']
    simpa [mul_assoc] using elim_le hp ih i j
  | skip q _ _ ih =>
    intro i j
    have hM : 0 ≤ M := (abs_nonneg _).trans (hA i j)
    refine (ih i j).trans ?_
    gcongr
    exacts [by norm_num, by omega]

/-! ### Step 2: the example with three rows -/

/-- `K` is the largest absolute value of an entry of `B`. -/
def Largest (B : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) : Prop :=
  IsGreatest {x | ∃ i j, x = |B i j|} K

/-- The matrix of part (b). -/
def E : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; -1, 1, 1; -1, -1, 1]

/-- The matrix after the first step. What remains is `(1, 2; -1, 2)`. -/
def E₁ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 2; 0, -1, 2]

theorem first_step : ColumnPivot E univ 0 0 ∧ FullPivot E univ univ 0 0 ∧ elim E univ 0 0 = E₁ := by
  refine ⟨⟨mem_univ _, by norm_num [E], fun i _ => by fin_cases i <;> norm_num [E]⟩,
    ⟨mem_univ _, mem_univ _, by norm_num [E],
      fun i _ j _ => by fin_cases i <;> fin_cases j <;> norm_num [E]⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [elim, E, E₁]

theorem largest_start : Largest E 1 ∧ Largest E₁ 2 := by
  constructor
  · refine ⟨⟨0, 0, by norm_num [E]⟩, ?_⟩
    rintro _ ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num [E]
  · refine ⟨⟨1, 2, by norm_num [E₁]⟩, ?_⟩
    rintro _ ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num [E₁]

/-- With exchange of rows only, the second pivot is `1` (the solution) or `-1`. -/
theorem rows_only : elim E₁ {1, 2} 1 1 = !![1, 0, 1; 0, 1, 2; 0, 0, 4] ∧
    elim E₁ {1, 2} 2 1 = !![1, 0, 1; 0, 0, 4; 0, -1, 2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [elim, E₁]

/-- With exchange of columns too, the second pivot is one of the two entries `2`; the solution
takes the first, and the last entry becomes `-1 - 1 = -2`. -/
theorem both : elim E₁ {1, 2} 1 2 = !![1, 0, 1; 0, 1, 2; 0, -2, 0] ∧
    elim E₁ {1, 2} 2 2 = !![1, 0, 1; 0, 2, 0; 0, -1, 2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [elim, E₁]

/-- With exchange of rows only, the largest entry after the second step is `4`, for each pivot that
is allowed. -/
theorem rows_largest (p : Fin 3) (hp : ColumnPivot E₁ {1, 2} p 1) :
    Largest (elim E₁ {1, 2} p 1) 4 := by
  obtain ⟨hp, -, -⟩ := hp
  rcases (by simpa using hp : p = 1 ∨ p = 2) with rfl | rfl
  · rw [rows_only.1]
    refine ⟨⟨2, 2, by norm_num⟩, ?_⟩
    rintro _ ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [rows_only.2]
    refine ⟨⟨1, 2, by norm_num⟩, ?_⟩
    rintro _ ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num

/-- With the largest entry of the whole remaining matrix as pivot, the largest entry after the
second step is `2`, for each pivot that is allowed. -/
theorem both_largest (p q : Fin 3) (hp : FullPivot E₁ {1, 2} {1, 2} p q) :
    Largest (elim E₁ {1, 2} p q) 2 := by
  obtain ⟨hp, hq, -, hm⟩ := hp
  have h2 := hm 1 (by simp) 2 (by simp)
  rcases (by simpa using hp : p = 1 ∨ p = 2) with rfl | rfl <;>
    rcases (by simpa using hq : q = 1 ∨ q = 2) with rfl | rfl
  · norm_num [E₁] at h2
  · rw [both.1]
    refine ⟨⟨1, 2, by norm_num⟩, ?_⟩
    rintro _ ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num
  · norm_num [E₁] at h2
  · rw [both.2]
    refine ⟨⟨1, 1, by norm_num⟩, ?_⟩
    rintro _ ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> norm_num

/-- The pivots of the solution are allowed. -/
theorem allowed : ColumnPivot E₁ {1, 2} 1 1 ∧ FullPivot E₁ {1, 2} {1, 2} 1 2 := by
  constructor
  · refine ⟨by simp, by norm_num [E₁], fun i hi => ?_⟩
    rcases (by simpa using hi : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num [E₁]
  · refine ⟨by simp, by simp, by norm_num [E₁], fun i hi j hj => ?_⟩
    rcases (by simpa using hi : i = 1 ∨ i = 2) with rfl | rfl <;>
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl <;> norm_num [E₁]

/-- Certifies `x.lin.numeric.growth.solution`. -/
theorem growth :
    -- (a)
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (R : Finset (Fin n)) (k : ℕ) (M : ℝ),
      (∀ i j, |A i j| ≤ M) → Run A k B R → ∀ i j, |B i j| ≤ 2 ^ k * M) ∧
    -- (b), the first step, which is the same in both ways
    (ColumnPivot E univ 0 0 ∧ FullPivot E univ univ 0 0 ∧ elim E univ 0 0 = E₁ ∧
      Largest E 1 ∧ Largest E₁ 2) ∧
    -- (b), the second step looking only at the columns
    ((∃ p, ColumnPivot E₁ {1, 2} p 1) ∧
      ∀ p, ColumnPivot E₁ {1, 2} p 1 → Largest (elim E₁ {1, 2} p 1) 4) ∧
    -- (b), the second step looking at the whole remaining matrix
    ((∃ p q, FullPivot E₁ {1, 2} {1, 2} p q) ∧
      ∀ p q, FullPivot E₁ {1, 2} {1, 2} p q → Largest (elim E₁ {1, 2} p q) 2) ∧
    -- the last step, with one row left, changes nothing
    (∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3), elim B {p} p q = B) :=
  ⟨fun _ _ _ _ _ _ hA h => growth_le hA h,
    ⟨first_step.1, first_step.2.1, first_step.2.2, largest_start.1, largest_start.2⟩,
    ⟨⟨1, allowed.1⟩, rows_largest⟩, ⟨⟨1, 2, allowed.2⟩, both_largest⟩, elim_single⟩

end Arche.Lessons.Next.C4Numeric.PivotGrowth
