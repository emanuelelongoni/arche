import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Rules on tables that respect columns

* `row_rules` certifies `cat.looks.row-rules.proof`;
* `false_invertible_columns` certifies `cat.looks.false-invertible-columns.witness`;
* `machines` certifies `x.cat.looks.machines.solution`.

A table with `n` rows and `k` columns is a `Matrix (Fin n) (Fin k) K`.
-/

namespace Arche.Lessons.Next.N6Looks.RowRules

open Matrix

/-! ## A rule that respects columns -/

/-- A rule on tables: for each width `k` a map from the tables with `n` rows and `k` columns to
the tables with `m` rows and `k` columns. -/
abbrev Rule (K : Type*) (n m : ℕ) :=
  ∀ k : ℕ, Matrix (Fin n) (Fin k) K → Matrix (Fin m) (Fin k) K

/-- The rule agrees with multiplication from the right by every matrix. -/
def RespectsColumns {K : Type*} [Semiring K] {n m : ℕ} (ρ : Rule K n m) : Prop :=
  ∀ (k l : ℕ) (A : Matrix (Fin n) (Fin k) K) (Q : Matrix (Fin k) (Fin l) K),
    ρ l (A * Q) = ρ k A * Q

/-- The rule is multiplication from the left by the matrix `M`. -/
def IsMul {K : Type*} [Semiring K] {n m : ℕ} (ρ : Rule K n m)
    (M : Matrix (Fin m) (Fin n) K) : Prop :=
  ∀ (k : ℕ) (A : Matrix (Fin n) (Fin k) K), ρ k A = M * A

/-- Step 1, over any semiring: put `I` in the place of `A` and `A` in the place of `Q`. -/
theorem isMul_one {K : Type*} [Semiring K] {n m : ℕ} {ρ : Rule K n m}
    (h : RespectsColumns ρ) : IsMul ρ (ρ n 1) := fun k A =>
  calc ρ k A = ρ k (1 * A) := by rw [Matrix.one_mul]
    _ = ρ n 1 * A := h n k 1 A

/-- Step 1, uniqueness: the matrix is the value at the identity matrix. -/
theorem eq_of_isMul {K : Type*} [Semiring K] {n m : ℕ} {ρ : Rule K n m}
    {M : Matrix (Fin m) (Fin n) K} (h : IsMul ρ M) : M = ρ n 1 := by
  rw [h n 1, Matrix.mul_one]

/-- A rule that is a matrix respects columns: the associative law. -/
theorem IsMul.respects {K : Type*} [Semiring K] {n m : ℕ} {ρ : Rule K n m}
    {M : Matrix (Fin m) (Fin n) K} (h : IsMul ρ M) : RespectsColumns ρ := fun k l A Q => by
  rw [h, h, Matrix.mul_assoc]

/-! ## Elementary row operations -/

/-- The elementary row operations on tables with `n` rows: exchange two rows, multiply a row by a
number other than `0`, add `c` times the row `i` to another row `j`. -/
inductive RowOp (K : Type*) [Field K] (n : ℕ)
  | swap (i j : Fin n) (h : i ≠ j)
  | scale (i : Fin n) (c : K) (h : c ≠ 0)
  | add (i j : Fin n) (h : i ≠ j) (c : K)

variable {K : Type*} [Field K] {n : ℕ}

/-- The table after one operation. -/
def RowOp.apply : RowOp K n → Rule K n n
  | .swap i j _, _, A => fun r => if r = i then A j else if r = j then A i else A r
  | .scale i c _, _, A => fun r => if r = i then c • A i else A r
  | .add i j _ c, _, A => fun r => if r = j then A j + c • A i else A r

/-- The table after a sequence of operations, the first of the list first. -/
def run : List (RowOp K n) → Rule K n n
  | [], _, A => A
  | o :: os, k, A => run os k (o.apply k A)

/-- The operation of the same kind that undoes a given one. -/
def RowOp.undo : RowOp K n → RowOp K n
  | .swap i j h => .swap i j h
  | .scale i c h => .scale i c⁻¹ (inv_ne_zero h)
  | .add i j h c => .add i j h (-c)

/-- Step 2: row `i` of `AQ` is row `i` of `A` times `Q`. -/
theorem row_mul {k l : ℕ} (A : Matrix (Fin n) (Fin k) K) (Q : Matrix (Fin k) (Fin l) K)
    (i : Fin n) : (A * Q) i = A i ᵥ* Q := rfl

/-- Step 2 for one operation. -/
theorem RowOp.respects (o : RowOp K n) : RespectsColumns o.apply := by
  intro k l A Q
  funext r
  rw [row_mul]
  cases o with
  | swap i j h => simp only [RowOp.apply, row_mul]; split_ifs <;> rfl
  | scale i c h => simp only [RowOp.apply, row_mul]; split_ifs <;> simp [Matrix.smul_vecMul]
  | add i j h c =>
    simp only [RowOp.apply, row_mul]
    split_ifs <;> simp [Matrix.add_vecMul, Matrix.smul_vecMul]

/-- Step 2: the same is true for operations one after the other. -/
theorem run_respects (os : List (RowOp K n)) : RespectsColumns (run os) := by
  induction os with
  | nil => intro k l A Q; rfl
  | cons o os ih => intro k l A Q; simp only [run]; rw [o.respects, ih]

/-- Step 3: each operation is undone by one of the same kind. -/
theorem RowOp.undo_apply (o : RowOp K n) (k : ℕ) (B : Matrix (Fin n) (Fin k) K) :
    o.undo.apply k (o.apply k B) = B := by
  funext r
  cases o with
  | swap i j h =>
    simp only [RowOp.undo, RowOp.apply]
    split_ifs <;> simp_all
  | scale i c h =>
    simp only [RowOp.undo, RowOp.apply]
    split_ifs <;> simp_all [smul_smul]
  | add i j h c =>
    simp only [RowOp.undo, RowOp.apply]
    split_ifs <;> simp_all

theorem RowOp.undo_undo (o : RowOp K n) : o.undo.undo = o := by
  cases o <;> simp [RowOp.undo]

/-- Undo the operations in reverse order. -/
def undoAll (os : List (RowOp K n)) : List (RowOp K n) := (os.map RowOp.undo).reverse

theorem run_append (os ps : List (RowOp K n)) (k : ℕ) (B : Matrix (Fin n) (Fin k) K) :
    run (os ++ ps) k B = run ps k (run os k B) := by
  induction os generalizing B with
  | nil => rfl
  | cons o os ih => simp only [List.cons_append, run, ih]

/-- Step 3: first the sequence, then its undoing, changes nothing. -/
theorem run_undoAll (os : List (RowOp K n)) (k : ℕ) (B : Matrix (Fin n) (Fin k) K) :
    run (undoAll os) k (run os k B) = B := by
  induction os generalizing B with
  | nil => rfl
  | cons o os ih =>
    have : undoAll (o :: os) = undoAll os ++ [o.undo] := by simp [undoAll]
    rw [this, run_append]
    simp only [run]
    rw [ih, o.undo_apply]

theorem undoAll_undoAll (os : List (RowOp K n)) : undoAll (undoAll os) = os := by
  have : (RowOp.undo ∘ RowOp.undo : RowOp K n → RowOp K n) = id := funext RowOp.undo_undo
  simp [undoAll, List.map_reverse, this]

/-- Step 3: first the undoing, then the sequence, changes nothing. -/
theorem run_run_undoAll (os : List (RowOp K n)) (k : ℕ) (B : Matrix (Fin n) (Fin k) K) :
    run os k (run (undoAll os) k B) = B := by
  simpa only [undoAll_undoAll] using run_undoAll (undoAll os) k B

/-- Step 3: a sequence that turns `A` into the identity turns the identity into the inverse. -/
theorem run_one_eq_inv (os : List (RowOp K n)) (A : Matrix (Fin n) (Fin n) K)
    (hA : run os n A = 1) :
    A * run os n 1 = 1 ∧ run os n 1 * A = 1 ∧ run os n 1 = A⁻¹ := by
  set M := run os n 1 with hM
  set M' := run (undoAll os) n 1 with hM'
  -- the sequence and its undoing are the matrices `M` and `M'`
  have hrun : IsMul (run os) M := isMul_one (run_respects os)
  have hundo : IsMul (run (undoAll os)) M' := isMul_one (run_respects (undoAll os))
  have h1 : M' * M = 1 := by rw [← hundo n M, hM, run_undoAll]
  have h2 : M * M' = 1 := by rw [← hrun n M', hM', run_run_undoAll]
  have hMA : M * A = 1 := by rw [← hrun n A, hA]
  have hAM' : A = M' := by
    calc A = M' * M * A := by rw [h1, Matrix.one_mul]
      _ = M' := by rw [Matrix.mul_assoc, hMA, Matrix.mul_one]
  have hAM : A * M = 1 := by rw [hAM', h1]
  exact ⟨hAM, hMA, (Matrix.inv_eq_right_inv hAM).symm⟩

/-- Certifies `cat.looks.row-rules.proof`. Part (a): a rule that respects columns is multiplication
by exactly one matrix, its value at the identity matrix, and every `ρ k` is linear. Part (b): a
sequence of elementary row operations that turns `A` into the identity matrix turns the identity
matrix into the two-sided inverse of `A`. -/
theorem row_rules (K : Type*) [Field K] (m n : ℕ) :
    (∀ ρ : Rule K n m, RespectsColumns ρ →
      (∃! M : Matrix (Fin m) (Fin n) K, IsMul ρ M) ∧ IsMul ρ (ρ n 1) ∧
      ∀ k, ∃ L : Matrix (Fin n) (Fin k) K →ₗ[K] Matrix (Fin m) (Fin k) K, ∀ A, L A = ρ k A) ∧
    ∀ (os : List (RowOp K n)) (A : Matrix (Fin n) (Fin n) K), run os n A = 1 →
      A * run os n 1 = 1 ∧ run os n 1 * A = 1 ∧ run os n 1 = A⁻¹ := by
  refine ⟨fun ρ h => ⟨⟨ρ n 1, isMul_one h, fun M hM => eq_of_isMul hM⟩, isMul_one h, fun k => ?_⟩,
    fun os A hA => run_one_eq_inv os A hA⟩
  have hM := isMul_one h k
  exact ⟨{ toFun := ρ k
           map_add' := fun A B => by rw [hM, hM A, hM B, Matrix.mul_add]
           map_smul' := fun c A => by rw [hM, hM A, Matrix.mul_smul, RingHom.id_apply] },
    fun _ => rfl⟩

/-! ## Only the invertible column operations -/

/-- The rule of the example: multiply a table by its rank. -/
noncomputable def timesRank (n : ℕ) : Rule ℝ n n := fun _ A => (A.rank : ℝ) • A

/-- Step 1: the columns of `AQ` are combinations of the columns of `A`. -/
theorem span_col_mul_le {n k l : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin l) ℝ) :
    Submodule.span ℝ (Set.range (A * Q).col) ≤ Submodule.span ℝ (Set.range A.col) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have : (A * Q).col j = ∑ s, Q s j • A.col s := by
    ext i
    simp [Matrix.col, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- Step 1: for invertible `Q` the tables `A` and `AQ` have the same rank. -/
theorem rank_mul_of_isUnit {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : IsUnit Q) : (A * Q).rank = A.rank := by
  obtain ⟨Q', hQ', -⟩ := isUnit_iff_exists.mp hQ
  have hback : A * Q * Q' = A := by rw [Matrix.mul_assoc, hQ', Matrix.mul_one]
  have h := span_col_mul_le (A * Q) Q'
  rw [hback] at h
  have hspan := le_antisymm (span_col_mul_le A Q) h
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col, hspan]

/-- Step 1: the rule agrees with every invertible matrix from the right. -/
theorem timesRank_mul {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ)
    (hQ : IsUnit Q) : timesRank n k (A * Q) = timesRank n k A * Q := by
  simp only [timesRank]
  rw [rank_mul_of_isUnit A Q hQ, Matrix.smul_mul]

/-- The matrix with the entry `1` in the corner has rank `1`. -/
theorem rank_corner : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  have : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [this, Matrix.rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · rfl
  · simp at hi

/-- Step 2: the rule is no matrix. -/
theorem timesRank_no_matrix : ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsMul (timesRank 2) M := by
  rintro ⟨M, hM⟩
  have h2 : M = (2 : ℝ) • 1 := by
    have := hM 2 1
    rw [Matrix.mul_one] at this
    simpa [timesRank, Matrix.rank_one] using this.symm
  have h1 := hM 2 !![1, 0; 0, 0]
  simp only [timesRank] at h1
  rw [rank_corner, h2] at h1
  have := congrFun (congrFun h1 0) 0
  norm_num [Matrix.smul_apply] at this

/-- Certifies `cat.looks.false-invertible-columns.witness`. The rule that multiplies a table with
two rows by its rank agrees with every invertible matrix from the right and is not multiplication
by a matrix. So the claim, for all `n` and all such rules, is false. -/
theorem false_invertible_columns :
    (∀ (k : ℕ) (A : Matrix (Fin 2) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ), IsUnit Q →
      timesRank 2 k (A * Q) = timesRank 2 k A * Q) ∧
    (¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsMul (timesRank 2) M) ∧
    ¬ ∀ (n : ℕ) (ρ : Rule ℝ n n),
      (∀ (k : ℕ) (A : Matrix (Fin n) (Fin k) ℝ) (Q : Matrix (Fin k) (Fin k) ℝ), IsUnit Q →
        ρ k (A * Q) = ρ k A * Q) →
      ∃ M : Matrix (Fin n) (Fin n) ℝ, IsMul ρ M :=
  ⟨fun _ => timesRank_mul, timesRank_no_matrix,
    fun h => timesRank_no_matrix (h 2 (timesRank 2) fun _ => timesRank_mul)⟩

/-! ## Four machines -/

/-- Rule (a): exchange the first two rows, then add twice the new first row to the third. -/
noncomputable def machineA : Rule ℝ 3 3 := run [.swap 0 1 (by decide), .add 0 2 (by decide) 2]

/-- Rule (b): replace every entry by its square. -/
def machineB : Rule ℝ 3 3 := fun _ A i j => A i j ^ 2

/-- Rule (c): replace each column by the column of its partial sums, from top to bottom. -/
def machineC : Rule ℝ 3 3 := fun _ A i j => ∑ r ∈ Finset.Iic i, A r j

/-- The first entry of a column that is not zero, and `0` for the zero column. -/
noncomputable def leading (v : Fin 3 → ℝ) : ℝ :=
  if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else v 2

/-- Rule (d): divide each column that is not zero by its first entry that is not zero. -/
noncomputable def machineD : Rule ℝ 3 3 := fun _ A i j =>
  if A.col j = 0 then A i j else A i j / leading (A.col j)

/-- The column with the entries `1, 0, 0`. -/
def firstColumn : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]

/-- The column operation that doubles the only column. -/
def double : Matrix (Fin 1) (Fin 1) ℝ := !![2]

/-- Step 1: the value of rule (a) at the identity matrix. -/
theorem machineA_one : machineA 3 1 = !![0, 1, 0; 1, 0, 0; 0, 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [machineA, run, RowOp.apply, Matrix.one_apply]

/-- Step 1: rule (a) is a sequence of row operations, so `isMul_one` applies. -/
theorem machineA_isMul : IsMul machineA !![0, 1, 0; 1, 0, 0; 0, 2, 1] :=
  machineA_one ▸ isMul_one (run_respects _)

/-- Step 2: doubling the column `1, 0, 0` multiplies the result of rule (b) by `4`, not by `2`. -/
theorem machineB_double :
    machineB 1 (firstColumn * double) = (4 : ℝ) • machineB 1 firstColumn ∧
    machineB 1 (firstColumn * double) ≠ machineB 1 firstColumn * double := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [machineB, firstColumn, double, Matrix.mul_apply]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num [machineB, firstColumn, double, Matrix.mul_apply] at this

/-- Step 3: the entries of the partial sums are those of the product. -/
theorem machineC_isMul : IsMul machineC !![1, 0, 0; 1, 1, 0; 1, 1, 1] := by
  intro k A
  have h0 : (Finset.Iic 0 : Finset (Fin 3)) = {0} := by decide
  have h1 : (Finset.Iic 1 : Finset (Fin 3)) = {0, 1} := by decide
  have h2 : (Finset.Iic 2 : Finset (Fin 3)) = {0, 1, 2} := by decide
  ext i j
  fin_cases i <;>
    simp [machineC, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, add_assoc]

/-- Step 4: rule (d) sends the column `1, 0, 0` and its double both to `1, 0, 0`, but doubling after
the rule gives `2, 0, 0`. -/
theorem machineD_double :
    machineD 1 firstColumn = firstColumn ∧ machineD 1 (firstColumn * double) = firstColumn ∧
    machineD 1 firstColumn * double = !![2; 0; 0] ∧
    machineD 1 (firstColumn * double) ≠ machineD 1 firstColumn * double := by
  have hc : firstColumn.col 0 ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [firstColumn, Matrix.col] at this
  have hd : (firstColumn * double).col 0 ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [firstColumn, double, Matrix.col, Matrix.mul_apply] at this
  have h1 : machineD 1 firstColumn = firstColumn := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [machineD, ite_eq_right hc]
    simp [leading, firstColumn, Matrix.col]
  have h2 : machineD 1 (firstColumn * double) = firstColumn := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [machineD, ite_eq_right hd]
    fin_cases i <;> simp [leading, firstColumn, double, Matrix.col, Matrix.mul_apply]
  have h3 : firstColumn * double = !![2; 0; 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [firstColumn, double, Matrix.mul_apply]
  refine ⟨h1, h2, by rw [h1, h3], ?_⟩
  rw [h1, h2, h3]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num [firstColumn] at this

/-- Certifies `x.cat.looks.machines.solution`. The rules (a) and (c) are multiplication by the
matrices given, and by no other. The rules (b) and (d) do not agree with doubling the column
`1, 0, 0`, so they are multiplication by no matrix. -/
theorem machines :
    (∀ M, IsMul machineA M ↔ M = !![0, 1, 0; 1, 0, 0; 0, 2, 1]) ∧
    (machineB 1 (firstColumn * double) ≠ machineB 1 firstColumn * double ∧
      ¬ ∃ M, IsMul machineB M) ∧
    (∀ M, IsMul machineC M ↔ M = !![1, 0, 0; 1, 1, 0; 1, 1, 1]) ∧
    (machineD 1 (firstColumn * double) ≠ machineD 1 firstColumn * double ∧
      ¬ ∃ M, IsMul machineD M) := by
  refine ⟨fun M => ⟨fun h => ?_, fun h => h ▸ machineA_isMul⟩,
    ⟨machineB_double.2, fun ⟨M, hM⟩ => machineB_double.2 (hM.respects _ _ _ _)⟩,
    fun M => ⟨fun h => ?_, fun h => h ▸ machineC_isMul⟩,
    ⟨machineD_double.2.2.2, fun ⟨M, hM⟩ => machineD_double.2.2.2 (hM.respects _ _ _ _)⟩⟩
  · rw [eq_of_isMul h, machineA_one]
  · rw [eq_of_isMul h, ← eq_of_isMul machineC_isMul]

end Arche.Lessons.Next.N6Looks.RowRules
