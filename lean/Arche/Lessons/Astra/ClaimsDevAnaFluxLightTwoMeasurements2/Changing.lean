import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Changing
noncomputable section
open Real

def flux (t : ℝ) := 6*t - t^2

/-- Faraday's law with the positive boundary orientation. -/
theorem certificate (work : ℝ → ℝ)
    (law : ∀ t, work t = -deriv flux t) :
    (∀ t, work t = 2*t - 6) ∧ work 0 = -6 ∧ work 3 = 0 ∧ work 5 = 4 ∧
    ∀ t, flux t ≤ flux 3 := by
  have H (t : ℝ) : work t = 2*t - 6 := by
    have d := (((hasDerivAt_id' t).const_mul (6:ℝ)).sub ((hasDerivAt_id' t).pow 2))
    rw [law]
    unfold flux
    erw [d.deriv]
    norm_num
  refine ⟨H,by rw [H]; norm_num,by rw [H]; norm_num,by rw [H]; norm_num,?_⟩
  intro t
  unfold flux
  nlinarith [sq_nonneg (t-3)]
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Changing
