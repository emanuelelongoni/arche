import Arche.Lessons.Linear.Pivots
import Mathlib.Tactic

/-! The matrix whose entry is the smaller of its row number and its column number.
Indices start at zero here, so the row numbered `i` in the prose is the row `i - 1`. -/

namespace Arche.Lessons.Linear.SmallerIndex
open Matrix Arche.Pivots
variable (K : Type*) [Field K] (n : ℕ)

/-- The entry is the smaller of the row number and the column number, both counted from one. -/
def smaller : Matrix (Fin n) (Fin n) K :=
  fun i j => ((min (i.val + 1) (j.val + 1) : ℕ) : K)

/-- Ones on and below the diagonal, and zeros elsewhere. -/
def onesBelow : Matrix (Fin n) (Fin n) K := fun i j => if j ≤ i then 1 else 0

/-- Ones on and above the diagonal, and zeros elsewhere. -/
def onesAbove : Matrix (Fin n) (Fin n) K := fun i j => if i ≤ j then 1 else 0

/-- The matrix `A` with the entry at the position `(p, p)` replaced by `c`. -/
def replaceAt {K : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (p : Fin n) (c : K) :
    Matrix (Fin n) (Fin n) K := fun i j => if i = p ∧ j = p then c else A i j

/-- The display of the problem for `n = 4`. -/
theorem four : smaller K 4 = !![1,1,1,1; 1,2,2,2; 1,2,3,3; 1,2,3,4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [smaller]

/-- Step 1, the count: the numbers `k` with `k ≤ i` and `k ≤ j` are the first `min i j` ones. -/
theorem count (i j : Fin n) :
    (Finset.univ.filter fun k : Fin n => k ≤ i ∧ k ≤ j).card = min (i.val + 1) (j.val + 1) := by
  have interval : (Finset.univ.filter fun k : Fin n => k ≤ i ∧ k ≤ j) = Finset.Iic (min i j) := by
    ext k
    simp
  rw [interval, Fin.card_Iic, Fin.val_min]
  omega

/-- Step 1: each term of the sum is one or zero, and the sum counts the common ones. -/
theorem product : onesBelow K n * onesAbove K n = smaller K n := by
  ext i j
  have term (k : Fin n) :
      onesBelow K n i k * onesAbove K n k j = if k ≤ i ∧ k ≤ j then 1 else 0 := by
    by_cases a : k ≤ i <;> by_cases b : k ≤ j <;> simp [onesBelow, onesAbove, a, b]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => term k, Finset.sum_boole, count]
  rfl

/-- The first factor is lower triangular. -/
theorem below : (onesBelow K n).IsLowerTriangular := fun _ _ h => ite_eq_right (not_le_of_gt h)

/-- The second factor is upper triangular. -/
theorem above : (onesAbove K n).IsUpperTriangular := fun _ _ h => ite_eq_right (not_le_of_gt h)

/-- Step 1: the two factors have the shape that an LU factorisation asks for. -/
theorem factors : LU (smaller K n) (onesBelow K n) (onesAbove K n) :=
  ⟨below K n, fun i => ite_eq_left (le_refl i), above K n, product K n⟩

/-- Step 1, the remark on elimination: subtracting the first row from every other row clears the
first column and leaves the same kind of matrix with one row less in the lower right. The first row
of what is left is a row of ones, which is the first row of `onesAbove`. -/
theorem eliminate :
    (∀ j, smaller K (n + 1) 0 j = 1) ∧
    (∀ i : Fin n, smaller K (n + 1) i.succ 0 - smaller K (n + 1) 0 0 = 0) ∧
    ∀ i j : Fin n,
      smaller K (n + 1) i.succ j.succ - smaller K (n + 1) 0 j.succ = smaller K n i j := by
  refine ⟨fun j => by simp [smaller], fun i => by simp [smaller], fun i j => ?_⟩
  have shift : min (i.val + 1 + 1) (j.val + 1 + 1) = min (i.val + 1) (j.val + 1) + 1 := by omega
  simp only [smaller, Fin.val_succ, Fin.val_zero, shift]
  simp

/-- The determinant of the lower factor is one. -/
theorem det_below : (onesBelow K n).det = 1 := by
  rw [det_of_isLowerTriangular _ (below K n)]
  exact Finset.prod_eq_one fun i _ => ite_eq_left (le_refl i)

/-- Step 2: both factors have ones on the diagonal, so the determinant is one. -/
theorem det_smaller : (smaller K n).det = 1 := by
  have upper : (onesAbove K n).det = 1 := by
    rw [det_of_isUpperTriangular (above K n)]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (le_refl i)
  rw [← product, det_mul, det_below, upper, one_mul]

variable {n}

/-- Step 3: the changed corner of the upper factor is used only at the corner of the product,
where the sum becomes `(n - 1) + (1 + c - n) = c`. -/
theorem corner_product (p : Fin n) (last : p.val + 1 = n) (c : K) :
    onesBelow K n * replaceAt (onesAbove K n) p (1 + c - n) = replaceAt (smaller K n) p c := by
  have top (k : Fin n) : k ≤ p := by
    rw [Fin.le_def]
    have := k.isLt
    omega
  ext i j
  by_cases corner : i = p ∧ j = p
  · rw [corner.1, corner.2]
    have others : ∑ k ∈ Finset.univ.erase p,
        onesBelow K n p k * replaceAt (onesAbove K n) p (1 + c - n) k p = (n : K) - 1 := by
      have ones (k) (h : k ∈ Finset.univ.erase p) :
          onesBelow K n p k * replaceAt (onesAbove K n) p (1 + c - n) k p = 1 := by
        simp [onesBelow, replaceAt, onesAbove, top k, Finset.ne_of_mem_erase h]
      rw [Finset.sum_congr rfl ones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
        Finset.card_univ, Fintype.card_fin, nsmul_one, Nat.cast_sub (by omega), Nat.cast_one]
    have own : onesBelow K n p p * replaceAt (onesAbove K n) p (1 + c - n) p p = 1 + c - n := by
      simp [onesBelow, replaceAt]
    rw [Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ p), others, own]
    simp only [replaceAt, and_self, ite_true]
    ring
  · have same : (onesBelow K n * replaceAt (onesAbove K n) p (1 + c - n)) i j =
        (onesBelow K n * onesAbove K n) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases used : k = p ∧ j = p
      · -- column `n` of `L` is zero above its last entry
        have zero : onesBelow K n i k = 0 := by
          refine ite_eq_right fun h => corner ⟨le_antisymm (top i) (used.1 ▸ h), used.2⟩
        rw [zero, zero_mul, zero_mul]
      · rw [replaceAt, ite_eq_right used]
    rw [same, product, replaceAt, ite_eq_right corner]

/-- Step 3: the determinant after the corner is replaced by `c`. -/
theorem det_corner (p : Fin n) (last : p.val + 1 = n) (c : K) :
    (replaceAt (smaller K n) p c).det = c - n + 1 := by
  have upper : (replaceAt (onesAbove K n) p (1 + c - n)).IsUpperTriangular := by
    intro i j h
    have off : ¬ (i = p ∧ j = p) := fun e => absurd h (by rw [e.1, e.2]; exact lt_irrefl _)
    rw [replaceAt, ite_eq_right off]
    exact above K n h
  have diagonal : (replaceAt (onesAbove K n) p (1 + c - n)).det = 1 + c - n := by
    rw [det_of_isUpperTriangular upper, Finset.prod_eq_single p]
    · simp [replaceAt]
    · intro i _ h
      simp [replaceAt, onesAbove, h]
    · exact fun h => absurd (Finset.mem_univ p) h
  rw [← corner_product K p last, det_mul, det_below, diagonal]
  ring

/-- x.lin.pivot.smaller-index.solution. For every field and every `n ≥ 1`: the LU factorisation,
the determinant, the corner entry `n`, and the only value of the corner that makes the
determinant zero. -/
theorem smallerIndex (hn : 1 ≤ n) :
    LU (smaller K n) (onesBelow K n) (onesAbove K n) ∧
    (smaller K n).det = 1 ∧
    let p : Fin n := ⟨n - 1, by omega⟩
    smaller K n p p = n ∧
    ∀ c : K, (replaceAt (smaller K n) p c).det = c - n + 1 ∧
      ((replaceAt (smaller K n) p c).det = 0 ↔ c = n - 1) := by
  have last : n - 1 + 1 = n := by omega
  refine ⟨factors K n, det_smaller K n, ?_, fun c => ?_⟩
  · simp [smaller, last]
  · have value := det_corner K ⟨n - 1, by omega⟩ last c
    refine ⟨value, ?_⟩
    rw [value]
    constructor <;> intro h
    · linear_combination h
    · rw [h]
      ring

end Arche.Lessons.Linear.SmallerIndex
