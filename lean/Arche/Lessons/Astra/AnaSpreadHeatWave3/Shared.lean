import Mathlib
open Real
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Shared

def K (t x : ℝ) := 1 / √(4*π*t)*exp (-x^2/(4*t))
def u (x t : ℝ) := K t (x-1)+K t (x+1)

end Arche.Lessons.Astra.AnaSpreadHeatWave3.Shared
