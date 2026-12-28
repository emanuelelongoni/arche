import Mathlib

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Many

open Real

theorem certificate (x : ℝ) (hx : 2 ≤ x) :
    1/3 * x / log x ≤ Nat.primeCounting ⌊x⌋₊ ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 7*x / log x := by
  have p : 0 < x := by linarith
  have l : 0 < log x := log_pos (by linarith)
  have low : 2/3 < log 2 := by linarith [log_two_gt_d9]
  have lh : log 2 ≤ log x := log_le_log (by norm_num) hx
  constructor
  · rw [div_le_iff₀ l]
    let n := ⌊x⌋₊
    have hn : 2 ≤ n := Nat.le_floor (by simpa)
    have le : (n:ℝ) ≤ x := Nat.floor_le p.le
    have lt : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
    by_cases h : 4 ≤ n
    · have np : (4:ℝ) ≤ n := by exact_mod_cast h
      have ll : log n ≤ log x := log_le_log (by linarith) le
      have b := (div_le_iff₀ (log_pos (show 1 < (n:ℝ) by linarith))).mp
        (Chebyshev.pi_ge_of_four_le h)
      refine le_trans ?_ (b.trans (mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg _)))
      nlinarith
    · change _ ≤ (Nat.primeCounting n : ℝ) * log x
      interval_cases n
      · rw [show Nat.primeCounting 2 = 1 by decide, Nat.cast_one, one_mul]
        norm_num at lt
        have h := log_le_sub_one_of_pos (show 0 < 2/x by positivity)
        rw [log_div (by norm_num) p.ne'] at h
        have a : 2/x ≤ 5/3 - x/3 := by
          rw [div_le_iff₀ p]
          nlinarith
        linarith
      · rw [show Nat.primeCounting 3 = 2 by decide]
        norm_num at lt ⊢
        linarith
  · apply (Chebyshev.pi_le_log4_mul_div (show 1 < x by linarith)).trans
    have hl : log 4 = 2 * log 2 := by
      have h := log_pow (2:ℝ) 2
      norm_num at h
      exact h
    have hroot := log_le_sub_one_of_pos (sqrt_pos_of_pos p)
    rw [log_sqrt p.le] at hroot
    rw [log_sqrt p.le, hl, div_div_eq_mul_div]
    field_simp
    nlinarith [sq_sqrt p.le, sqrt_nonneg x, log_two_lt_d9]

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Many
