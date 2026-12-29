import Mathlib

open Real MeasureTheory
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Shared
noncomputable def K (t x : ℝ) := 1 / √(4*π*t) * exp (-(x^2)/(4*t))
noncomputable def u (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y, K t (x-y) * f y
end Arche.Lessons.Astra.AnaSpreadHeatWave1.Shared
