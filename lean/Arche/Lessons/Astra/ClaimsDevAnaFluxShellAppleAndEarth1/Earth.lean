import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Earth
noncomputable section

open Real

theorem moon :
    0.00269 < (9.82 : ℝ) / 60.3^2 ∧ (9.82 : ℝ) / 60.3^2 < 0.00271 ∧
    0.00272 < (2*π/(27.32*86400))^2 * 384400000 ∧
    (2*π/(27.32*86400))^2 * 384400000 < 0.00273 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2
    linarith
  · have h := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
    linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Earth
