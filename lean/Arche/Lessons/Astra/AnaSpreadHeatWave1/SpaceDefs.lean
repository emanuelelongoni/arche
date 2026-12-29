import Arche.Lessons.Pde.MeanValue
open MeasureTheory Metric Set Filter Topology
open Arche.Lessons.Pde.MeanValue
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDefs

def m (h : E 3 → ℝ) (x : E 3) (r : ℝ) :=
  (∫ θ : S 3, h (x + r • θ.val) ∂σ 3) / (σ 3).real univ

def lap (h : E 3 → ℝ) (x : E 3) := ∑ i, D (D h i) i x
end Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDefs
