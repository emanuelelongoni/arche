import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegralGaussianUnderTheBell1.Bounds

/-- Left and right endpoint sums on the unit intervals from 1 to n.
The extra term at n is strictly positive even when n = 1. -/
theorem diff (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : 1 ≤ n) :
    0 < (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ p) -
      (∫ x in (1 : ℝ)..(n : ℝ), x ^ (-p)) ∧
    (∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ^ p) -
      (∫ x in (1 : ℝ)..(n : ℝ), x ^ (-p)) ≤ 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have anti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc 1 (1 + (m : ℝ))) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx.1) hxy
        (neg_nonpos.mpr hp.le)
    have term (i : ℕ) : 1 / ((i : ℝ) + 1) ^ p = (1 + (i : ℝ)) ^ (-p) := by
      rw [one_div, add_comm, Real.rpow_neg (by positivity)]
    simp_rw [term]
    rw [Nat.cast_succ, add_comm (m : ℝ) 1]
    constructor
    · rw [Finset.sum_range_succ]
      exact sub_pos.mpr (anti.integral_le_sum.trans_lt (lt_add_of_pos_right _ (by positivity)))
    · rw [Finset.sum_range_succ', Nat.cast_zero, add_zero, Real.one_rpow]
      linarith [anti.sum_le_integral]

end Arche.Lessons.Astra.ClaimsDevAnaIntegralGaussianUnderTheBell1.Bounds
