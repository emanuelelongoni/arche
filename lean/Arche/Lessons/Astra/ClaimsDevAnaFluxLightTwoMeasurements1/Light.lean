import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Light
noncomputable section
open Real
theorem speed :
    2.997 * (10:ℝ)^8 < 1 / √(8.854 * (10:ℝ)^(-12:ℤ) * (1.2566 * (10:ℝ)^(-6:ℤ))) ∧
    1 / √(8.854 * (10:ℝ)^(-12:ℤ) * (1.2566 * (10:ℝ)^(-6:ℤ))) < 2.999 * (10:ℝ)^8 := by
  constructor
  · rw [lt_div_iff₀ (by positivity), ← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (by positivity)]
    norm_num
  · rw [div_lt_iff₀ (by positivity), ← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (by positivity)]
    norm_num

theorem standing (k c x : ℝ) :
    (∀ t, sin (k*(x-c*t)) + sin (k*(x+c*t)) = 2*sin (k*x)*cos (k*c*t)) ∧
    (∀ t, sin (k*(x-c*t)) - sin (k*(x+c*t)) = -2*cos (k*x)*sin (k*c*t)) ∧
    ((∀ t, sin (k*(x-c*t)) + sin (k*(x+c*t)) = 0) ↔ ∃ n : ℤ, n*π = k*x) := by
  have add (t : ℝ) : sin (k*(x-c*t)) + sin (k*(x+c*t)) = 2*sin (k*x)*cos (k*c*t) := by
    rw [mul_sub,mul_add,← mul_assoc k c t,sin_sub,sin_add]; ring
  refine ⟨add,?_,?_⟩
  · intro t
    rw [mul_sub,mul_add,← mul_assoc k c t,sin_sub,sin_add]; ring
  · rw [← Real.sin_eq_zero_iff]
    constructor
    · intro h
      have z := h 0
      rw [add] at z
      simpa using z
    · intro h t
      rw [add,h]; ring
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Light
