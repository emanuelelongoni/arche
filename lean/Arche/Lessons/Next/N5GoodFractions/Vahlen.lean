import Arche.Lessons.Approximation.ContinuedFraction

/-!
Of two neighbouring convergents one is very good (`nt.good-fractions.vahlen`).
The convergent `p_k / q_k` of `α` is `p α (k+1) / q α (k+1)`.
-/

namespace Arche.Lessons.Next.N5GoodFractions.Vahlen

open Arche.Lessons.Approximation.ContinuedFraction (p q convergents pos)

/-- Step 1. The number lies between the two convergents, so the errors add up to `1/(q q')`. -/
lemma sum_of_errors {α : ℝ} (h : Irrational α) (j : ℕ) :
    |α - p α (j + 1) / q α (j + 1)| + |α - p α (j + 2) / q α (j + 2)| =
      1 / (q α (j + 1) * q α (j + 2)) := by
  have q1 : (0 : ℝ) < q α (j + 1) := by exact_mod_cast (pos h j).2
  have q2 : (0 : ℝ) < q α (j + 2) := by exact_mod_cast (pos h (j + 1)).2
  obtain ⟨-, -, -, -, e1, o1⟩ := convergents h j
  obtain ⟨d, -, -, -, e2, o2⟩ := convergents h (j + 1)
  have d' := congrArg (Int.cast : ℤ → ℝ) d
  push_cast at d'
  -- the convergents differ by `1/(q q')`
  have diff : (p α (j + 2) / q α (j + 2) - p α (j + 1) / q α (j + 1) : ℝ) =
      (-1) ^ j * (1 / (q α (j + 1) * q α (j + 2))) := by
    rw [pow_succ] at d'
    rw [div_sub_div _ _ q2.ne' q1.ne', mul_one_div]
    congr 1
    · linarith
    · ring
  rcases Nat.even_or_odd j with g | g
  · have h1 := e1 g
    have h2 := o2 g.add_one
    rw [g.neg_one_pow, one_mul] at diff
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  · have h1 := o1 g
    have h2 := e2 g.add_one
    rw [g.neg_one_pow] at diff
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    linarith

/-- `nt.good-fractions.vahlen`. For `k ≥ 1` one of the convergents with the numbers `k - 1` and `k`
has an error less than one half over the square of its denominator. -/
theorem vahlen {α : ℝ} (h : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    |α - p α k / q α k| < 1 / (2 * (q α k : ℝ) ^ 2) ∨
      |α - p α (k + 1) / q α (k + 1)| < 1 / (2 * (q α (k + 1) : ℝ) ^ 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change |α - p α (j + 1) / q α (j + 1)| < _ ∨ |α - p α (j + 2) / q α (j + 2)| < _
  have S := sum_of_errors h j
  have q1 := (pos h j).2
  have q2 := (pos h (j + 1)).2
  have co : IsCoprime (q α (j + 1)) (q α (j + 2)) := by
    have d := (convergents h (j + 1)).1
    rcases neg_one_pow_eq_or ℤ (j + 1) with s | s <;> rw [s] at d
    · exact ⟨-p α (j + 2), p α (j + 1), by linarith⟩
    · exact ⟨p α (j + 2), -p α (j + 1), by linarith⟩
  have irr := h.ne_rational (p α (j + 1)) (q α (j + 1))
  change 0 < q α (j + 2) at q2
  by_contra! H
  obtain ⟨h1, h2⟩ := H
  change 1 / (2 * (q α (j + 2) : ℝ) ^ 2) ≤ |α - p α (j + 2) / q α (j + 2)| at h2
  -- Step 2: the denominators are equal
  have q1' : (0 : ℝ) < q α (j + 1) := by exact_mod_cast q1
  have q2' : (0 : ℝ) < q α (j + 2) := by exact_mod_cast q2
  have sq : (1 / (q α (j + 1) : ℝ) - 1 / q α (j + 2)) ^ 2 ≤ 0 := by
    have e : (1 / (q α (j + 1) : ℝ) - 1 / q α (j + 2)) ^ 2 =
        2 * (1 / (2 * (q α (j + 1) : ℝ) ^ 2) + 1 / (2 * (q α (j + 2) : ℝ) ^ 2)
          - 1 / (q α (j + 1) * q α (j + 2))) := by
      field_simp
      ring
    rw [e]; linarith
  have e0 := sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm sq (sq_nonneg _)))
  have eq : q α (j + 2) = q α (j + 1) := by
    rw [one_div, one_div, inv_inj] at e0
    exact_mod_cast e0.symm
  -- so both are one, and each error is one half
  have one : q α (j + 1) = 1 := by
    rw [eq] at co
    rcases Int.isUnit_iff.mp (isCoprime_self.mp co) with u | u <;> omega
  rw [eq, one] at S h2
  rw [one] at h1 irr
  push_cast at S h1 h2 irr
  norm_num at S h1 h2 irr
  have half : |α - p α (j + 1)| = 1 / 2 := by linarith
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp half with g | g
  · exact h.ne_rational (2 * p α (j + 1) + 1) 2 (by push_cast; linarith)
  · exact h.ne_rational (2 * p α (j + 1) - 1) 2 (by push_cast; linarith)

end Arche.Lessons.Next.N5GoodFractions.Vahlen
