import Arche.Lessons.Tilings.Counts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.AllSignsPlus.Claim5

open Arche.Lessons.Tilings Shared Counts

/-!
Certificate for the claim `m5` of `dev.lin.det.permanent.all-signs-plus`, stated in the problem
"Two rows of any length".

Squares, neighbours and tilings are those of `Arche.Lessons.Tilings.Shared`.
-/

/-- The board with two rows and the columns `0, …, n - 1`. -/
def board (n : ℕ) : Finset Cell := Finset.Ico 0 (n : ℤ) ×ˢ Finset.Ico 0 2

/-- The number of the tilings of the board with two rows and `n` columns. -/
noncomputable def T (n : ℕ) : ℕ := {S | IsTiling (board n) S}.ncard

/-- The `n` by `n` matrix with `a` on the diagonal, `b` directly beside it and 0 elsewhere. -/
def band (a b : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
  if i = j then a else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then b else 0

/-- The determinant of the matrix with 1 on the diagonal and i beside it. -/
noncomputable def D (n : ℕ) : ℂ := (band 1 Complex.I n).det

/-! ### Tilings -/

theorem T_zero : T 0 = 1 := count_empty

theorem T_one : T 1 = 1 := by
  change count (board 1) = 1
  rw [count_forced (0, 0) (0, 1) (by decide) (by decide) (by decide) (by decide)]
  exact count_empty

/-- The last column is covered by an upright domino or by two lying ones. -/
theorem T_step (n : ℕ) : T (n + 2) = T (n + 1) + T n := by
  change count (board (n + 2)) = count (board (n + 1)) + count (board n)
  rw [count_cases ((n : ℤ) + 1, 0) ((n : ℤ) + 1, 1) ((n : ℤ), 0) (by simp [board]; omega)
    (by simp [board]; omega) (by simp [board]) (by simp [Adj, RowAdj, ColAdj])
    (by simp [Adj, RowAdj, ColAdj]) (by simp)
    (by rintro ⟨p, q⟩; simp [board, Adj, RowAdj, ColAdj]; omega)]
  rw [count_forced (R := board (n + 2) \ {((n : ℤ) + 1, 0), ((n : ℤ), 0)}) ((n : ℤ) + 1, 1)
    ((n : ℤ), 1) (by simp [board]; omega) (by simp [board]) (by simp [Adj, RowAdj, ColAdj])
    (by rintro ⟨p, q⟩; simp [board, Adj, RowAdj, ColAdj]; omega)]
  congr 2
  · ext ⟨p, q⟩; simp [board]; omega
  · ext ⟨p, q⟩; simp [board]; omega

/-! ### Determinants -/

theorem band_zero (a b : ℂ) : (band a b 0).det = 1 := Matrix.det_fin_zero

theorem band_one (a b : ℂ) : (band a b 1).det = a := by
  simp [band]

/-- The rule for the determinants of these matrices. -/
theorem band_step (a b : ℂ) (n : ℕ) :
    (band a b (n + 2)).det = a * (band a b (n + 1)).det - b ^ 2 * (band a b n).det := by
  -- the part without the first row and the first two columns
  have h2 : ((band a b (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).det =
      b * (band a b n).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · have : ((band a b (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
          (Fin.succAbove 0) Fin.succ = band a b n := by
        ext i j
        simp [band, Fin.ext_iff, Fin.succAbove, Fin.lt_def]
      rw [this]
      simp [band, Fin.ext_iff, Fin.succAbove]
    · intro i _
      simp [band, Fin.ext_iff, Fin.succAbove]
  have h1 : (band a b (n + 2)).submatrix Fin.succ (Fin.succAbove 0) = band a b (n + 1) := by
    ext i j
    simp [band, Fin.ext_iff]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · rw [h1, Fin.succ_zero_eq_one, h2]
    simp [band, Fin.ext_iff]
    ring
  · intro i _
    simp [band, Fin.ext_iff]

theorem D_step (n : ℕ) : D (n + 2) = D (n + 1) + D n := by
  rw [D, band_step, Complex.I_sq, D, D]
  ring

/-- Two sequences with the same rule and the same first values are equal. -/
theorem D_eq_T (n : ℕ) : D n = T n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [T_zero, D, band_zero]; norm_num
  | one => rw [T_one, D, band_one]; norm_num
  | more n h1 h2 => rw [D_step, T_step, h1, h2]; push_cast; ring

theorem band_I (n : ℕ) : (band Complex.I 1 n).det = Complex.I ^ n * D n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [D, band_zero, band_zero]; norm_num
  | one => rw [D, band_one, band_one]; norm_num
  | more n h1 h2 =>
    rw [band_step, h1, h2, D_step]
    linear_combination (-(Complex.I ^ n * D n)) * Complex.I_sq

/-- The claim `m5`. -/
theorem certificate :
    -- the numbers of tilings
    (T 1 = 1 ∧ T 2 = 2 ∧ (∀ n, 3 ≤ n → T n = T (n - 1) + T (n - 2)) ∧ T 8 = 34) ∧
    -- the determinants satisfy the same rule with the same first values
    (D 1 = 1 ∧ D 2 = 2 ∧ ∀ n, 3 ≤ n → D n = D (n - 1) + D (n - 2)) ∧
    -- i on the diagonal and 1 beside it
    (∀ n, (band Complex.I 1 n).det = Complex.I ^ n * D n) ∧
    -- so the absolute value of this determinant is `D n`, and this is the number of tilings
    (∀ n, D n = T n ∧ ‖(band Complex.I 1 n).det‖ = T n) := by
  have t2 : T 2 = 2 := by rw [T_step 0, T_one, T_zero]
  refine ⟨⟨T_one, t2, fun n hn => ?_, ?_⟩, ⟨?_, ?_, fun n hn => ?_⟩, band_I, fun n => ⟨D_eq_T n, ?_⟩⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact T_step (n + 1)
  · rw [T_step 6, T_step 5, T_step 4, T_step 3, T_step 2, T_step 1, t2, T_one]
  · rw [D_eq_T, T_one]; norm_num
  · rw [D_eq_T, t2]; norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact D_step (n + 1)
  · rw [band_I, D_eq_T, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    simp

end Arche.Developments.AllSignsPlus.Claim5
