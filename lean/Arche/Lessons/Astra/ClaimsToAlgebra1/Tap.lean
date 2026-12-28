import Mathlib
namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Tap
open MeasureTheory Set Real Filter Topology
noncomputable section

def k (c ω t : ℝ) := 1/ω * exp (-c*t) * sin (ω*t)

theorem certificate (c : ℝ) (hc : 0 ≤ c) (cl : c < 1) :
    let ω := √(1-c^2)
    ∀ t : ℝ, k c ω t + exp (-c*π/ω) * k c ω (t-π/ω) = 0 := by
  intro ω t
  have hp : 0 < ω := sqrt_pos.mpr (by nlinarith)
  have e : exp (-c*π/ω) * exp (-c*(t-π/ω)) = exp (-c*t) := by
    rw [← exp_add]; congr 1; ring
  unfold k
  rw [mul_sub ω, mul_div_cancel₀ _ hp.ne', sin_sub_pi]
  linear_combination -(1/ω*sin (ω*t))*e

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Tap
