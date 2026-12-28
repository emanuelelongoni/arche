import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Material
noncomputable section
open Real

/-- Speed in the source-free wave law. -/
def speed (ε μ : ℝ) := 1 / √(ε * μ)

theorem certificate (ε μ : ℝ) (he : 0 < ε) (hm : 0 < μ) :
    0 < speed ε μ ∧
    speed (4*ε) μ = speed ε μ / 2 ∧
    speed ε (9*μ) = speed ε μ / 3 ∧
    speed (4*ε) (9*μ) = speed ε μ / 6 := by
  have scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      speed (a^2*ε) (b^2*μ) = speed ε μ / (a*b) := by
    unfold speed
    rw [show a^2*ε*(b^2*μ) = (a*b)^2*(ε*μ) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_pos ha hb).le]
    ring
  refine ⟨by unfold speed; positivity,?_,?_,?_⟩
  · convert scale 2 1 (by norm_num) (by norm_num) using 1 <;> norm_num
  · convert scale 1 3 (by norm_num) (by norm_num) using 1 <;> norm_num
  · convert scale 2 3 (by norm_num) (by norm_num) using 1 <;> norm_num
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Material
