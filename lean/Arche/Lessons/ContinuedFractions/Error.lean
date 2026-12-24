import Arche.Lessons.Approximation.ContinuedFraction

namespace Arche.Lessons.ContinuedFractions.Error

open Arche.Lessons.Approximation.ContinuedFraction

noncomputable section

/-- The quotient `β_k = q_{k-1}/q_k`. Recall that `q x k` stores `q_{k-1}`. -/
def beta (x : ℝ) (k : ℕ) : ℝ := q x k / q x (k+1)

variable {x : ℝ} (h : Irrational x)
include h

lemma digit_pos (k : ℕ) : 1 ≤ a x (k+1) :=
  Int.le_floor.mpr (by push_cast; exact (large h k).le)

lemma q_pos (k : ℕ) : (0:ℝ) < q x (k+1) := by exact_mod_cast (pos h k).2

/-- Step 1, the signed form: insert the formula for the number and use the determinant. -/
lemma signed (k : ℕ) :
    x - p x (k+1) / q x (k+1) =
      (-1)^k / ((t x (k+1) + beta x k) * (q x (k+1):ℝ)^2) := by
  have Q := q_pos h k
  have Q0 : (0:ℝ) ≤ q x k := by exact_mod_cast (pos h k).1
  have T := large h k
  have D : 0 < t x (k+1) * q x (k+1) + q x k :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) Q) Q0
  have d := congrArg (Int.cast : ℤ → ℝ) (det x k)
  push_cast at d
  have first : x - p x (k+1) / q x (k+1) =
      (p x k * q x (k+1) - p x (k+1) * q x k) /
        (q x (k+1) * (t x (k+1) * q x (k+1) + q x k)) := by
    conv => lhs; lhs; rw [value h k]
    rw [div_sub_div _ _ D.ne' Q.ne']
    congr 1 <;> ring
  have second : (t x (k+1) + beta x k) * (q x (k+1):ℝ)^2 =
      q x (k+1) * (t x (k+1) * q x (k+1) + q x k) := by
    unfold beta
    field_simp
  rw [first, second]
  congr 1
  linarith

/-- Step 2: divide the recursion of the denominators by `q_{k-1}`. -/
lemma beta_step (k : ℕ) : 1 / beta x (k+1) = a x (k+1) + beta x k := by
  have Q := q_pos h k
  unfold beta
  rw [one_div_div, show q x (k+1+1) = a x (k+1) * q x (k+1) + q x k from rfl]
  push_cast
  field_simp

omit h in
lemma beta_zero (x : ℝ) : beta x 0 = 0 := by simp [beta, q]

lemma beta_pos (k : ℕ) : 0 < beta x (k+1) := div_pos (q_pos h k) (q_pos h (k+1))

lemma beta_nonneg (k : ℕ) : 0 ≤ beta x k := by
  cases k with
  | zero => rw [beta_zero]
  | succ k => exact (beta_pos h k).le

lemma beta_le (k : ℕ) : beta x k ≤ 1 := by
  cases k with
  | zero => rw [beta_zero]; exact zero_le_one
  | succ k =>
    have A : (1:ℝ) ≤ a x (k+1) := by exact_mod_cast digit_pos h k
    have E : 1 ≤ 1 / beta x (k+1) := by
      rw [beta_step h]; linarith [beta_nonneg h k]
    exact (one_le_div (beta_pos h k)).mp E

lemma beta_lt (k : ℕ) : beta x (k+2) < 1 := by
  have A : (1:ℝ) ≤ a x (k+2) := by exact_mod_cast digit_pos h (k+1)
  have E : 1 < 1 / beta x (k+2) := by
    rw [beta_step h (k+1)]; linarith [beta_pos h k]
  exact (one_lt_div (beta_pos h (k+1))).mp E

/-- nt.continued-fractions.error.proof. The exact error of a convergent (a), the
quotients of the denominators (b), and the two bounds by the next digit (c).
The convergent `p_k/q_k` is `p x (k+1) / q x (k+1)`. -/
theorem error :
    (∀ k, |x - p x (k+1) / q x (k+1)| =
      1 / ((t x (k+1) + beta x k) * (q x (k+1):ℝ)^2)) ∧
    (beta x 0 = 0 ∧ (∀ k, 1 ≤ k → 1 / beta x k = a x k + beta x (k-1)) ∧
      (∀ k, 1 ≤ k → 0 < beta x k ∧ beta x k ≤ 1) ∧ ∀ k, 2 ≤ k → beta x k < 1) ∧
    ∀ k, 1 / (((a x (k+1):ℝ) + 2) * (q x (k+1):ℝ)^2) < |x - p x (k+1) / q x (k+1)| ∧
      |x - p x (k+1) / q x (k+1)| < 1 / ((a x (k+1):ℝ) * (q x (k+1):ℝ)^2) := by
  have A (k : ℕ) : |x - p x (k+1) / q x (k+1)| =
      1 / ((t x (k+1) + beta x k) * (q x (k+1):ℝ)^2) := by
    have P : 0 < (t x (k+1) + beta x k) * (q x (k+1):ℝ)^2 :=
      mul_pos (by linarith [large h k, beta_nonneg h k]) (pow_pos (q_pos h k) 2)
    rw [signed h, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos P]
  refine ⟨A, ⟨beta_zero x, ?_, ?_, ?_⟩, fun k => ?_⟩
  · rintro (_|k) hk
    · omega
    · exact beta_step h k
  · rintro (_|k) hk
    · omega
    · exact ⟨beta_pos h k, beta_le h _⟩
  · rintro (_|_|k) hk
    · omega
    · omega
    · exact beta_lt h k
  · have Q := pow_pos (q_pos h k) 2
    have a1 : (1:ℝ) ≤ a x (k+1) := by exact_mod_cast digit_pos h k
    have lo : (a x (k+1):ℝ) < t x (k+1) := gap h (k+1)
    have hi : t x (k+1) < a x (k+1) + 1 := Int.lt_floor_add_one _
    have b0 := beta_nonneg h k
    have b1 := beta_le h k
    rw [A k]
    exact ⟨one_div_lt_one_div_of_lt (mul_pos (by linarith) Q)
        (mul_lt_mul_of_pos_right (by linarith) Q),
      one_div_lt_one_div_of_lt (mul_pos (by linarith) Q)
        (mul_lt_mul_of_pos_right (by linarith) Q)⟩

end
end Arche.Lessons.ContinuedFractions.Error
