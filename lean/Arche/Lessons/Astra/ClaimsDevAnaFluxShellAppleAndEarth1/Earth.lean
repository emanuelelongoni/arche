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

theorem cavity {E : Type*} [AddCommGroup E] [Module ℝ E] (G ρ : ℝ) (x c : E) :
    -((4*π/3)*G*ρ) • x + ((4*π/3)*G*ρ) • (x-c) = -((4*π/3)*G*ρ) • c ∧
    (G*ρ ≠ 0 → (-((4*π/3)*G*ρ) • x + ((4*π/3)*G*ρ) • (x-c) = 0 ↔ c = 0)) := by
  have eq : -((4*π/3)*G*ρ) • x + ((4*π/3)*G*ρ) • (x-c) = -((4*π/3)*G*ρ) • c := by
    rw [smul_sub, neg_smul, neg_smul]
    abel
  refine ⟨eq, fun h => ?_⟩
  have hn : (4*π/3)*G*ρ ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero (by positivity) h
  rw [eq, smul_eq_zero, or_iff_right (neg_ne_zero.mpr hn)]

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Earth
