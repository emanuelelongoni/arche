import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificates for `ring.cancel.rectangular.proof` and `ring.cancel.eg-hundred`.
-/

namespace Arche.Lessons.Next.N1Cancel.Rectangular

open Matrix Finset

section Exchange

variable {R : Type*} [Ring R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- Step 1. Both products of `1 - uv` and `1 + uwv` are `1`. -/
theorem products (u : Matrix m n R) (v : Matrix n m R) (w : Matrix n n R)
    (hr : (1 - v * u) * w = 1) (hl : w * (1 - v * u) = 1) :
    (1 - u * v) * (1 + u * w * v) = 1 ∧ (1 + u * w * v) * (1 - u * v) = 1 := by
  have h1 : v * u * w = w - 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul] at hr
    rw [← hr, sub_sub_cancel]
  have h2 : w * (v * u) = w - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hl
    rw [← hl, sub_sub_cancel]
  constructor
  · calc (1 - u * v) * (1 + u * w * v) = 1 - u * v + u * w * v - u * (v * u * w) * v := by
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - u * v + u * w * v - u * (w - 1) * v := by rw [h1]
      _ = 1 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          abel
  · calc (1 + u * w * v) * (1 - u * v) = 1 - u * v + u * w * v - u * (w * (v * u)) * v := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - u * v + u * w * v - u * (w - 1) * v := by rw [h2]
      _ = 1 := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          abel

/-- One direction of step 2. -/
theorem unit_of_unit (u : Matrix m n R) (v : Matrix n m R) (h : IsUnit (1 - v * u)) :
    IsUnit (1 - u * v) := by
  obtain ⟨⟨a, w, hr, hl⟩, rfl⟩ := h
  obtain ⟨p, q⟩ := products u v w hr hl
  exact ⟨⟨_, _, p, q⟩, rfl⟩

/-- `ring.cancel.rectangular.proof`. For a column-shaped `u` and a row-shaped `v` over any ring: a
two-sided inverse `w` of `1 - vu` gives the two-sided inverse `1 + uwv` of `1 - uv`, and `1 - uv`
is invertible if and only if `1 - vu` is. -/
theorem rectangular (u : Matrix m n R) (v : Matrix n m R) :
    (∀ w : Matrix n n R, (1 - v * u) * w = 1 → w * (1 - v * u) = 1 →
      (1 - u * v) * (1 + u * w * v) = 1 ∧ (1 + u * w * v) * (1 - u * v) = 1) ∧
    (IsUnit (1 - u * v) ↔ IsUnit (1 - v * u)) :=
  ⟨products u v, unit_of_unit v u, unit_of_unit u v⟩

end Exchange

section Hundred

/-- The matrix with `2` on the diagonal and `1` everywhere else. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := of fun i j => if i = j then 2 else 1

/-- The matrix with all entries `1`. -/
def J (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := of fun _ _ => 1

/-- The column with `n` entries `1`. -/
def u (n : ℕ) : Matrix (Fin n) (Fin 1) ℚ := of fun _ _ => 1

/-- The row with `n` entries `-1`. -/
def v (n : ℕ) : Matrix (Fin 1) (Fin n) ℚ := of fun _ _ => -1

theorem M_eq (n : ℕ) : M n = 1 + J n := by
  ext i j
  by_cases h : i = j
  · subst h; norm_num [M, J]
  · simp [M, J, h]

theorem uv (n : ℕ) : u n * v n = -J n := by
  ext i j
  simp [u, v, J, Matrix.mul_apply]

theorem vu (n : ℕ) : v n * u n = of fun _ _ => -(n : ℚ) := by
  ext i j
  simp [u, v, Matrix.mul_apply]

theorem J_sq (n : ℕ) : J n * J n = (n : ℚ) • J n := by
  ext i j
  simp [J, Matrix.mul_apply]

/-- The inverse of the `1 × 1` matrix `1 - vu = n + 1`. -/
theorem small (n : ℕ) :
    (1 - v n * u n) * (of fun _ _ => 1 / ((n : ℚ) + 1)) = 1 ∧
    (of fun _ _ => 1 / ((n : ℚ) + 1)) * (1 - v n * u n) = 1 := by
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [vu]
  constructor <;>
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, univ_unique, sum_singleton, Matrix.sub_apply, of_apply,
      Fin.default_eq_zero, Matrix.one_apply_eq]
    field_simp
    ring

/-- `1 + u (1/(n+1)) v = 1 - J/(n+1)`. -/
theorem formula (n : ℕ) :
    1 + u n * (of fun _ _ => 1 / ((n : ℚ) + 1)) * v n = 1 - (1 / ((n : ℚ) + 1)) • J n := by
  ext i j
  simp [u, v, J, Matrix.mul_apply, sub_eq_add_neg]

/-- The powers of `-J`, summed: the bracket is `1 - n + n² - ⋯`. -/
theorem partial_sum (n K : ℕ) :
    ∑ k ∈ range (K + 1), (-J n) ^ k = 1 - (∑ k ∈ range K, (-(n : ℚ)) ^ k) • J n := by
  have pow (k : ℕ) : (-J n) ^ (k + 1) = -((-(n : ℚ)) ^ k • J n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, neg_mul_neg, smul_mul_assoc, J_sq, smul_smul, ← neg_smul]
      congr 1
      ring
  rw [sum_range_succ', pow_zero, sum_congr rfl fun k _ => pow k, sum_neg_distrib, ← sum_smul,
    neg_add_eq_sub]

/-- For `n ≥ 2` the partial sums of `1 - n + n² - ⋯` grow beyond all bounds in absolute value. -/
theorem unbounded (n : ℕ) (hn : 2 ≤ n) (B : ℚ) :
    ∃ K₀, ∀ K ≥ K₀, B < |∑ k ∈ range K, (-(n : ℚ)) ^ k| := by
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (B * (n + 1) + 1) (by linarith : (1 : ℚ) < n)
  refine ⟨K₀, fun K hK => ?_⟩
  have h1 : (n : ℚ) ^ K₀ ≤ (n : ℚ) ^ K := pow_le_pow_right₀ (by linarith) hK
  have h2 : (∑ k ∈ range K, (-(n : ℚ)) ^ k) * (n + 1) = 1 - (-(n : ℚ)) ^ K := by
    have := geom_sum_mul (-(n : ℚ)) K
    linarith
  have h3 : |(-(n : ℚ)) ^ K| = (n : ℚ) ^ K := by rw [abs_pow, abs_neg, Nat.abs_cast]
  have h4 : |(-(n : ℚ)) ^ K| - |(1 : ℚ)| ≤ |(1 : ℚ) - (-(n : ℚ)) ^ K| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  rw [← h2, abs_mul, abs_of_pos (by linarith : (0 : ℚ) < (n : ℚ) + 1), h3, abs_one] at h4
  have h5 : B * (n + 1) < |∑ k ∈ range K, (-(n : ℚ)) ^ k| * (n + 1) := by linarith
  exact lt_of_mul_lt_mul_right h5 (by linarith)

/-- For `n ≥ 2` the partial sums change their sign at each step. -/
theorem changing_signs (n : ℕ) (hn : 2 ≤ n) (m : ℕ) :
    0 < ∑ k ∈ range (2 * m + 1), (-(n : ℚ)) ^ k ∧
    ∑ k ∈ range (2 * m + 2), (-(n : ℚ)) ^ k < 0 := by
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h (K : ℕ) : (∑ k ∈ range K, (-(n : ℚ)) ^ k) * (n + 1) = 1 - (-(n : ℚ)) ^ K := by
    have := geom_sum_mul (-(n : ℚ)) K
    linarith
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by linarith
  constructor
  · refine pos_of_mul_pos_left (b := (n : ℚ) + 1) ?_ hpos.le
    rw [h, Odd.neg_pow ⟨m, rfl⟩]
    have : (0 : ℚ) < (n : ℚ) ^ (2 * m + 1) := by positivity
    linarith
  · refine neg_of_mul_neg_left (b := (n : ℚ) + 1) ?_ hpos.le
    rw [h, Even.neg_pow ⟨m + 1, by ring⟩]
    have : (1 : ℚ) < (n : ℚ) ^ (2 * m + 2) := one_lt_pow₀ (by linarith) (by omega)
    linarith

/-- `ring.cancel.eg-hundred`. The matrix `M = 1 + J` is `1 - uv` for the column `u` of ones and the
row `v` of entries `-1`, `vu` is the `1 × 1` matrix `-n`, the inverse of `1 - vu` is `1/(n+1)`, and
the exchange gives the two-sided inverse `1 - J/(n+1)` of `M`; its entries for `n = 100`; the test
with `J² = nJ`; the partial sums of the series and their growth and changing signs for `n ≥ 2`; and the value
`1/(1 - x)` at `x = -n`. -/
theorem hundred (n : ℕ) (_hn : 1 ≤ n) :
    (M n = 1 + J n ∧ u n * v n = -J n ∧ M n = 1 - u n * v n ∧
      v n * u n = of fun _ _ => -(n : ℚ)) ∧
    ((1 - v n * u n) * (of fun _ _ => 1 / ((n : ℚ) + 1)) = 1 ∧
      (of fun _ _ => 1 / ((n : ℚ) + 1)) * (1 - v n * u n) = 1) ∧
    1 + u n * (of fun _ _ => 1 / ((n : ℚ) + 1)) * v n = 1 - (1 / ((n : ℚ) + 1)) • J n ∧
    (M n * (1 - (1 / ((n : ℚ) + 1)) • J n) = 1 ∧ (1 - (1 / ((n : ℚ) + 1)) • J n) * M n = 1) ∧
    (∀ i j : Fin 100, (1 - (1 / (((100 : ℕ) : ℚ) + 1)) • J 100) i j =
      if i = j then 100 / 101 else -(1 / 101)) ∧
    (J n * J n = (n : ℚ) • J n ∧ (1 + J n) * (1 - (1 / ((n : ℚ) + 1)) • J n) = 1) ∧
    (∀ K, ∑ k ∈ range (K + 1), (-J n) ^ k = 1 - (∑ k ∈ range K, (-(n : ℚ)) ^ k) • J n) ∧
    (2 ≤ n → ∀ B : ℚ, ∃ K₀, ∀ K ≥ K₀, B < |∑ k ∈ range K, (-(n : ℚ)) ^ k|) ∧
    (2 ≤ n → ∀ m, 0 < ∑ k ∈ range (2 * m + 1), (-(n : ℚ)) ^ k ∧
      ∑ k ∈ range (2 * m + 2), (-(n : ℚ)) ^ k < 0) ∧
    1 / (1 - (-(n : ℚ))) = 1 / ((n : ℚ) + 1) := by
  have hM : M n = 1 - u n * v n := by rw [uv, sub_neg_eq_add, M_eq]
  obtain ⟨s1, s2⟩ := small n
  obtain ⟨p, q⟩ := (rectangular (u n) (v n)).1 _ s1 s2
  rw [formula, ← hM] at p q
  refine ⟨⟨M_eq n, uv n, hM, vu n⟩, ⟨s1, s2⟩, formula n, ⟨p, q⟩, ?_, ⟨J_sq n, ?_⟩,
    partial_sum n, unbounded n, changing_signs n, by rw [sub_neg_eq_add, add_comm]⟩
  · intro i j
    by_cases h : i = j
    · subst h; norm_num [J]
    · norm_num [J, h, Matrix.one_apply]
  · -- the test: `1 + J - J/(n+1) - (n/(n+1)) J = 1`
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [add_mul, one_mul, mul_sub, mul_one, mul_smul_comm, J_sq, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, of_apply]
    field_simp
    ring

end Hundred

end Arche.Lessons.Next.N1Cancel.Rectangular
