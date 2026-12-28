import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Taylor

open Set

theorem certificate (y : ℝ → ℝ) (t h M : ℝ)
    (hy : ContDiffOn ℝ 2 y (uIcc t (t+h)))
    (bound : ∀ s ∈ uIoo t (t+h), |iteratedDeriv 2 y s| ≤ M) :
    |y (t+h) - y t - h * derivWithin y (uIcc t (t+h)) t| ≤ M * h^2 / 2 := by
  by_cases hh : t = t+h
  · have : h = 0 := by linarith
    simp [this]
  obtain ⟨s, hs, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hh
    (f := y) (by norm_num; exact hy)
  rw [taylorWithinEval_succ y 0] at he
  norm_num [iteratedDerivWithin_one, Nat.factorial] at he
  rw [sub_sub, he, abs_div, abs_mul, abs_pow, sq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bound s hs) (sq_nonneg _)) (by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Taylor
