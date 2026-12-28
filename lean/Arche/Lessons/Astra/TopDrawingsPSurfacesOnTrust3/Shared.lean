import Mathlib
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Shared
open MeasureTheory Set Real Filter Topology
noncomputable section

def wave (x : ℝ) := Real.exp (-1 / x^2) * Real.sin (1/x)

def graph (f : ℝ → ℝ) (x : ℝ) := (x, f x)
def arc (f : ℝ → ℝ) := graph f '' Icc (-1:ℝ) 1
def line (c : ℝ) := arc (fun _ => c)

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Shared
