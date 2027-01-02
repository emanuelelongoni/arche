import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContractBanachRepeatingAStep1.Steps
open Filter Nat

noncomputable def g : ℝ := (1 + Real.sqrt 5) / 2

lemma error (n : ℕ) : (fib (n+1) : ℝ) - g * fib n = (1-g)^n := by
  have golden : (1-g)*g = -1 := by
    unfold g
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fib_add_two, Nat.cast_add, pow_succ, ← ih]
    linear_combination (fib n : ℝ) * golden

theorem certificate :
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      IsLUB (Set.range (fun n : ℕ => ∑ j ∈ Finset.range (n+1), q^j)) (1/(1-q))) ∧
    ∀ x : ℕ → ℝ, x 0 = 2 → (∀ n, x (n+1) = 1 + 1 / x n) →
      ∀ n, x n = (fib (n+3) : ℝ) / fib (n+2) ∧
        x n - g = (1-g)^(n+2) / fib (n+2) ∧ g < x (2*n) ∧ x (2*n+1) < g := by
  constructor
  · intro q hq h
    apply isLUB_of_tendsto_atTop
    · apply monotone_nat_of_le_succ
      intro n
      rw [Finset.sum_range_succ _ (n+1)]
      exact le_add_of_nonneg_right (pow_nonneg hq _)
    · rw [one_div]
      exact (hasSum_geometric_of_lt_one hq h).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  intro x x0 step
  have pos (n : ℕ) : 0 < (fib (n+2) : ℝ) := by exact_mod_cast fib_pos.mpr (by omega : 0 < n+2)
  have ratio (n : ℕ) : x n = (fib (n+3) : ℝ) / fib (n+2) := by
    induction n with
    | zero => norm_num [x0, fib_add_two]
    | succ n ih =>
      rw [step, ih, fib_add_two (n := n+2), Nat.cast_add, one_div, inv_div, add_div,
        div_self (pos (n+1)).ne', add_comm]
  have diff (n : ℕ) : x n - g = (1-g)^(n+2) / fib (n+2) := by
    rw [ratio, ← error, sub_div, mul_div_cancel_right₀ _ (pos n).ne']
  intro n
  have neg : 1-g < 0 := by
    unfold g
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have even : 0 < (1-g)^(2*n+2) := by
    rw [show 2*n+2 = 2*(n+1) by omega, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero neg.ne) _
  refine ⟨ratio n,diff n,sub_pos.mp ?_,sub_neg.mp ?_⟩
  · rw [diff]
    exact div_pos even (pos _)
  · rw [diff,show 2*n+1+2 = (2*n+2)+1 by omega,pow_succ]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg even neg) (pos _)

end Arche.Lessons.Astra.ClaimsDevAnaContractBanachRepeatingAStep1.Steps
