import Arche.Lessons.Next.C4Numeric.Digits
import Arche.Lessons.Next.C4Numeric.PivotGrowth
import Mathlib.LinearAlgebra.Matrix.Block

/-!
`lin.numeric.false-pivoting.witness`: a matrix with entries `0`, `1`, `-1` for which elimination
with a largest pivot in each column ends with the entry `2 ^ (n - 1)`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.FalsePivoting

open Finset Arche.Lessons.Next.C4Numeric.PivotGrowth Arche.Lessons.Next.C4Numeric.Digits

/-- The matrix with `n = m + 1` rows: `1` on the diagonal and in the last column, `-1` below the
diagonal, `0` elsewhere. -/
def W (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if j = Fin.last m then 1 else if i = j then 1 else if j < i then -1 else 0

/-- The matrix for `n = 4`. -/
theorem W_four : W 3 = !![1, 0, 0, 1; -1, 1, 0, 1; -1, -1, 1, 1; -1, -1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, Fin.ext_iff]

/-- The matrix after `k` steps. -/
def stage (m k : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => if j = Fin.last m then 2 ^ min (i : ℕ) k else if i = j then 1
    else if j < i then (if (j : ℕ) < k then 0 else -1) else 0

/-- The rows not used in the first `k` steps, when the pivot row is always the first one left. -/
def left (m k : ℕ) : Finset (Fin (m + 1)) := univ.filter fun i => k ≤ (i : ℕ)

theorem stage_zero (m : ℕ) : stage m 0 = W m := by
  ext i j; simp [stage, W]

/-- What remains after `k` steps is a matrix of the same kind, with `2 ^ k` in place of `1` in the
last column. -/
theorem remains (m k : ℕ) (i j : Fin (m + 1)) (hi : k ≤ (i : ℕ)) (hj : k ≤ (j : ℕ)) :
    stage m k i j = if j = Fin.last m then 2 ^ k else W m i j := by
  simp only [stage, W, min_eq_right hi, not_lt.2 hj, ite_false]
  split_ifs <;> rfl

/-- All entries of the column that are left have the absolute value `1`, so the first row that is
left may be the pivot row. -/
theorem pivot (m : ℕ) (q : Fin (m + 1)) (hq : q ≠ Fin.last m) :
    ColumnPivot (stage m q) (left m q) q q := by
  have h1 : stage m q q q = 1 := by simp [stage, hq]
  refine ⟨by simp [left], by rw [h1]; norm_num, fun i hi => ?_⟩
  rw [h1, stage, ite_eq_right hq]
  split_ifs <;> norm_num

/-- One step: the pivot row is added to all rows below it. This makes the column `0` below the
pivot, changes nothing in the columns up to the last but one, and doubles the last column. -/
theorem step_eq (m : ℕ) (q : Fin (m + 1)) (hq : q ≠ Fin.last m) :
    elim (stage m q) (left m q) q q = stage m (q + 1) := by
  have h1 : stage m q q q = 1 := by simp [stage, hq]
  ext i j
  simp only [elim, left, mem_filter, mem_univ, true_and]
  split_ifs with h
  · have hqi : q < i := lt_of_le_of_ne h.1 (Ne.symm h.2)
    have h2 : stage m q i q = -1 := by simp [stage, hq, h.2, hqi]
    have hqi' : (q : ℕ) < i := hqi
    rw [h1, h2, div_one, neg_one_mul, sub_neg_eq_add]
    by_cases hj : j = Fin.last m
    · simp only [stage, hj, ite_true, min_self, min_eq_right hqi'.le,
        min_eq_right (by omega : (q : ℕ) + 1 ≤ i)]
      ring
    · simp only [stage, hj, ite_false, Fin.ext_iff, Fin.lt_def]
      split_ifs <;> first | omega | norm_num
  · have hiq : (i : ℕ) ≤ q := by
      by_contra hc
      exact h ⟨by omega, fun e => hc (by rw [e])⟩
    simp only [stage, min_eq_left hiq, min_eq_left (by omega : (i : ℕ) ≤ q + 1), Fin.ext_iff,
      Fin.lt_def]
    split_ifs <;> first | omega | rfl

theorem left_erase (m : ℕ) (q : Fin (m + 1)) : (left m q).erase q = left m (q + 1) := by
  ext i
  simp only [left, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]
  omega

/-- The elimination with the first remaining row as pivot row in each step. -/
theorem run (m k : ℕ) (hk : k ≤ m) : Run (W m) k (stage m k) (left m k) := by
  induction k with
  | zero =>
    have h := Run.start (A := W m)
    have e : left m 0 = univ := by simp [left]
    rw [stage_zero, e]; exact h
  | succ k ih =>
    have hq : (⟨k, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by simp [Fin.ext_iff]; omega
    have h := Run.step (A := W m) ⟨k, by omega⟩ ⟨k, by omega⟩ (ih (by omega)) (pivot m _ hq)
    rw [step_eq m _ hq] at h
    exact left_erase m ⟨k, by omega⟩ ▸ h

/-- After the `n - 1` steps the matrix is upper triangular, and its last entry is
`2 ^ (n - 1)`. -/
theorem final (m : ℕ) : (∀ i j, j < i → stage m m i j = 0) ∧
    stage m m (Fin.last m) (Fin.last m) = 2 ^ m := by
  refine ⟨fun i j h => ?_, by simp [stage]⟩
  have h1 : (j : ℕ) < i := h
  have h2 : j ≠ Fin.last m := fun e => by rw [e, Fin.val_last] at h1; omega
  simp only [stage, h2, ite_false, h.ne', h, ite_true]
  exact ite_eq_left (by omega)

/-- A step of the elimination does not change the determinant. -/
theorem det_elim {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (R : Finset (Fin n)) (p q : Fin n) :
    (elim A R p q).det = A.det := by
  refine (Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i => if i ∈ R ∧ i ≠ p then A i q / A p q else 0) p (by simp) fun i j => ?_).symm
  rw [elim_pivot_row]
  unfold elim
  split_ifs <;> ring

theorem det_run {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {R : Finset (Fin n)}
    (h : Run A k B R) : B.det = A.det := by
  induction h with
  | start => rfl
  | step p q _ _ ih => rw [det_elim, ih]
  | skip q _ _ ih => exact ih

/-- The determinant is `2 ^ (n - 1)`. -/
theorem det_W (m : ℕ) : (W m).det = 2 ^ m := by
  rw [← det_run (run m m le_rfl), Matrix.det_of_isUpperTriangular fun i j h => (final m).1 i j h,
    Fin.prod_univ_castSucc, (final m).2]
  have : ∀ i : Fin m, stage m m i.castSucc i.castSucc = 1 := fun i => by
    simp [stage, (Fin.castSucc_lt_last i).ne]
  simp [this]

theorem W_le (m : ℕ) (i j : Fin (m + 1)) : |W m i j| ≤ 1 := by
  unfold W; split_ifs <;> norm_num

/-- The claim `lin.numeric.false-pivoting`: no entry that occurs is larger in absolute value than
`n` times the largest entry. -/
def Claim : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A → ∀ (k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ)
    (R : Finset (Fin n)), Run A k B R → ∀ M : ℝ, (∀ i j, |A i j| ≤ M) → ∀ i j, |B i j| ≤ n * M

/-- For `n = 5` the last entry is `16`. -/
theorem claim_false : ¬ Claim := by
  intro h
  have hu : IsUnit (W 4) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_W]; exact isUnit_iff_ne_zero.2 (by norm_num)
  have := h 5 (W 4) hu 4 _ _ (run 4 4 le_rfl) 1 (W_le 4) (Fin.last 4) (Fin.last 4)
  rw [(final 4).2] at this
  norm_num at this

/-! ### Double precision beside `2 ^ 59` -/

/-- For `n = 60` the last entry is more than `5 · 10 ^ 17`. The next number of double precision
after it is larger by `128`, and `2 ^ 59 + 1` and `2 ^ 59 - 1` are rounded to `2 ^ 59`. -/
theorem double : (5 * 10 ^ 17 : ℝ) < 2 ^ 59 ∧ (2 ^ 59 : ℝ) ∈ Fl 2 53 ∧
    (2 ^ 59 + 128 : ℝ) ∈ Fl 2 53 ∧ (∀ f ∈ Fl 2 53, f ≤ 2 ^ 59 ∨ 2 ^ 59 + 128 ≤ f) ∧
    (∀ z, Nearest 2 53 (2 ^ 59 + 1) z ↔ z = 2 ^ 59) ∧
    (∀ z, Nearest 2 53 (2 ^ 59 - 1) z ↔ z = 2 ^ 59) := by
  have h0 : (2 ^ 59 : ℝ) ∈ Fl 2 53 :=
    Or.inr ⟨2 ^ 52, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩
  refine ⟨by norm_num, h0,
    Or.inr ⟨2 ^ 52 + 1, 7, by norm_num, by norm_num, Or.inl (by norm_num)⟩, fun f hf => ?_,
    fun z => ?_, fun z => ?_⟩
  · rcases grid le_rfl (by norm_num) 7 hf with h | ⟨k, rfl⟩
    · left; norm_num at h ⊢; exact h
    · rcases le_or_gt k (2 ^ 52) with h | h
      · left
        have : (k : ℝ) ≤ 2 ^ 52 := by exact_mod_cast h
        norm_num at this ⊢; linarith
      · right
        have : (2 ^ 52 + 1 : ℝ) ≤ k := by exact_mod_cast h
        norm_num at this ⊢; linarith
  · exact nearest_iff le_rfl (by norm_num) 7 (2 ^ 52) h0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) z
  · exact nearest_iff le_rfl (by norm_num) 6 (2 ^ 53) h0 (by norm_num) (by norm_num)
      (by norm_num) (by rw [abs_lt]; norm_num) z

/-! ### What is true -/

/-- While rows are left, each of the `n - |R|` steps with a pivot at most doubles the entries, and
the step with one row left changes nothing. So the entries never exceed `2 ^ (n - 1) M`. -/
theorem never_exceed {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {R : Finset (Fin n)} {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) (h : Run A k B R) : ∀ i j, |B i j| ≤ 2 ^ (n - 1) * M := by
  have key : ∀ i j, |B i j| ≤ 2 ^ (n - max 1 #R) * M := by
    induction h with
    | start =>
      intro i j
      have : n - max 1 #(univ : Finset (Fin n)) = 0 := by simp
      rw [this]; simpa using hA i j
    | @step B R p q _ hp ih =>
      have hc := card_erase_of_mem hp.1
      have hle : #R ≤ n := by simpa using card_le_univ R
      rcases Nat.lt_or_ge 1 #R with h1 | h1
      · intro i j
        have e : n - max 1 #(R.erase p) = n - max 1 #R + 1 := by omega
        rw [e, pow_succ']
        simpa [mul_assoc] using elim_le hp ih i j
      · have hR : R = {p} := by
          refine (eq_singleton_iff_unique_mem).2 ⟨hp.1, fun x hx => card_le_one.1 h1 x hx p hp.1⟩
        have e : n - max 1 #(R.erase p) = n - max 1 #R := by omega
        rw [e]
        intro i j
        have := ih i j
        rw [hR, elim_single]; rwa [hR] at this
    | skip q _ _ ih => exact ih
  intro i j
  have hM : 0 ≤ M := (abs_nonneg _).trans (hA i j)
  refine (key i j).trans ?_
  gcongr
  exacts [by norm_num, by omega]

/-- Certifies `lin.numeric.false-pivoting.witness`. -/
theorem falsePivoting :
    ¬ Claim ∧
    (∀ m : ℕ,
      (∀ k ≤ m, Run (W m) k (stage m k) (left m k)) ∧
      (∀ k, ∀ i j : Fin (m + 1), k ≤ (i : ℕ) → k ≤ (j : ℕ) →
        stage m k i j = if j = Fin.last m then 2 ^ k else W m i j) ∧
      (∀ i j, j < i → stage m m i j = 0) ∧
      stage m m (Fin.last m) (Fin.last m) = 2 ^ m ∧ (W m).det = 2 ^ m ∧ IsUnit (W m)) ∧
    (∀ (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (R : Finset (Fin n)) (M : ℝ),
      (∀ i j, |A i j| ≤ M) → Run A k B R → ∀ i j, |B i j| ≤ 2 ^ (n - 1) * M) :=
  ⟨claim_false, fun m => ⟨run m, remains m, (final m).1, (final m).2, det_W m, by
    rw [Matrix.isUnit_iff_isUnit_det, det_W]; exact isUnit_iff_ne_zero.2 (by positivity)⟩,
    fun _ _ _ _ _ _ hA h => never_exceed hA h⟩

end Arche.Lessons.Next.C4Numeric.FalsePivoting
