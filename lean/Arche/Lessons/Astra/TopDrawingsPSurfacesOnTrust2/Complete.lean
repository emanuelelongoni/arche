import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripTheorem
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.TwoSides

/-! Apply the constructed net with empty prescribed family. No strip, triangulation or edge-incidence hypothesis is left in either of the surface theorems. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Complete

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M]

theorem two_winds [IsManifold (𝓡 2) 1 M] [T2Space M] : Wind.TwoWinds M := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Plane M
  exact TwoWinds.certificate StripTheorem.empty.2

theorem two_sides (A : RayDegree.Embedded M) :
    TwoSides.Separation A.F ∧ TwoSides.Handles M := by
  let : T2Space M := A.emb.t2Space
  let : IsManifold (𝓡 2) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨s,h⟩ := TwoSides.certificate A
  exact ⟨s,h StripTheorem.empty.1⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Complete
