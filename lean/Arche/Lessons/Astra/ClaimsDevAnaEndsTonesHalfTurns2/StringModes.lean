import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.StringModes
open Real Set

theorem travel :
    (∫ _x : ℝ in (0:ℝ)..1, √(1/4 : ℝ)) = 1/2 ∧
    (∫ x : ℝ in (0:ℝ)..1, √(((1+x)^2)/1)) = 3/2 ∧
    (∫ x : ℝ in (1:ℝ)..exp 1, √(1/x^2)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const, sqrt_div (by norm_num)]
    norm_num
  · calc
      _ = ∫ x : ℝ in (0:ℝ)..1, 1+x := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [uIcc_of_le zero_le_one] at hx
        rw [div_one, sqrt_sq (by linarith [hx.1])]
      _ = _ := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (1:ℝ))) ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        norm_num
  · calc
      _ = ∫ x : ℝ in (1:ℝ)..exp 1, 1/x := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [uIcc_of_le (one_le_exp_iff.mpr zero_le_one)] at hx
        rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq (by linarith [hx.1])]
      _ = _ := by rw [integral_one_div_of_pos zero_lt_one (exp_pos _), div_one, log_exp]

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.StringModes
