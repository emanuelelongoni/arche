import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Euler

theorem certificate :
    (2 : ℝ) < 2.25 ∧ (2.25 : ℝ) < 1.1^10 ∧ 1.1^10 < Real.exp 1 ∧
    Real.exp 1 - 1.1^10 > 0.1 ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ z : ℕ → ℝ, z 0 = 1 →
      (∀ k < n, z (k+1) = z k + (1/n : ℝ) * z k) → z n = (1 + (1/n : ℝ))^n := by
  refine ⟨by norm_num, by norm_num, by linarith [Real.exp_one_gt_d9],
    by linarith [Real.exp_one_gt_d9], ?_⟩
  intro n _ z hz step
  suffices ∀ k ≤ n, z k = (1 + (1/n : ℝ))^k from this n le_rfl
  intro k hk
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [step k hk, ih (by omega), pow_succ]
    ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Euler
