import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SeventySevenYears.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.det.clever.seventy-seven-years`, stated in the opening and in the
section "Make zeros".

The time is counted in years of 365.25 days with 24 * 60 * 60 seconds each. The numbers
`(k - 1) * k` are added over `k = 2, ..., n`; the closed formulas are stated with rational or real
numbers, so that the subtraction and the division are the usual ones.
-/

open Filter Finset

/-- The sum of `(k - 1) * k` for `k = 2, ..., n` is `(n - 1) * n * (n + 1) / 3`. -/
theorem sum_steps (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 2 n, ((k : ℚ) - 1) * k = ((n : ℚ) - 1) * n * (n + 1) / 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- The number of steps divided by `n ^ 3 / 3` tends to 1. -/
theorem tendsto_quotient :
    Tendsto (fun n : ℕ => (((n : ℝ) - 1) * n * (n + 1) / 3 + (n - 1)) / ((n : ℝ) ^ 3 / 3))
      atTop (nhds 1) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_nhds_zero_nat
  have h' : Tendsto (fun n : ℕ => 1 + 2 * ((n : ℝ)⁻¹) ^ 2 - 3 * ((n : ℝ)⁻¹) ^ 3)
      atTop (nhds (1 + 2 * 0 ^ 2 - 3 * 0 ^ 3)) :=
    (tendsto_const_nhds.add ((h.pow 2).const_mul 2)).sub ((h.pow 3).const_mul 3)
  norm_num at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- the number of terms
    Nat.factorial 20 = 2432902008176640000 ∧
    -- the time in years, at `10 ^ 9` terms in a second
    (76 < (Nat.factorial 20 : ℚ) / 10 ^ 9 / (365.25 * (24 * 60 * 60)) ∧
      (Nat.factorial 20 : ℚ) / 10 ^ 9 / (365.25 * (24 * 60 * 60)) < 78) ∧
    -- the number of steps for size `n`, without the diagonal
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Icc 2 n, ((k : ℚ) - 1) * k = ((n : ℚ) - 1) * n * (n + 1) / 3) ∧
    -- size 20
    (∑ k ∈ Icc 2 20, (k - 1) * k = 2660 ∧ 2660 + 19 = 2679) ∧
    -- growth like `n ^ 3 / 3`
    Tendsto (fun n : ℕ => (((n : ℝ) - 1) * n * (n + 1) / 3 + (n - 1)) / ((n : ℝ) ^ 3 / 3))
      atTop (nhds 1) := by
  refine ⟨by decide, ?_, sum_steps, by decide, tendsto_quotient⟩
  have h : Nat.factorial 20 = 2432902008176640000 := by decide
  rw [h]
  norm_num

end Arche.Developments.SeventySevenYears.Claim1
