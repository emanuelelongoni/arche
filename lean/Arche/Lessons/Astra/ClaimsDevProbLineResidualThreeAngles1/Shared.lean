import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Shared
def pdf (k : ℕ) (t : ℝ) : ℝ :=
  Real.Gamma (((k:ℝ)+1)/2) / (Real.sqrt (Real.pi*k) * Real.Gamma ((k:ℝ)/2)) *
    (1+t^2/(k:ℝ)) ^ (-(((k:ℝ)+1)/2))
def bracket (f : ℝ → ℝ) (c : ℝ) : Prop :=
  (∫ x in (-(c-0.005))..(c-0.005), f x) < 19/20 ∧
  19/20 < (∫ x in (-(c+0.005))..(c+0.005), f x)
end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Shared

