import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.CrosscapTurn
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Fans

/-! Steps 5 and 6. Compare the integral second homology groups and apply the classification supplied by top.drawings.smooth-surfaces. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.NoCrosscaps

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Fans Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open Arche.Lessons.Singular Arche.Lessons.Singular.Chains
open Arche.Lessons.SurfaceWords Words Words.Gluing NormalForm SurfaceList
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {H : StripFields.Immersion M Orientation.R3} (n : Orientation.Normal H) (s : Fans.Strips M)

include n s

theorem excluded [Nonempty M] {k : ℕ} (hk : 1 ≤ k) :
    ¬ Nonempty (M ≃ₜ Surface (crosscaps k)) := by
  rintro ⟨e⟩
  have a := fundamental n s
  have b := CrosscapTurn.vanishes hk
  let f := LinearEquiv.ofBijective _ (Homotopy.partB (R := ℤ) e.toHomotopyEquiv 2)
  exact (not_nontrivial_iff_subsingleton.mpr b) f.injective.nontrivial

theorem handles [ConnectedSpace M] : ∃ g, Nonempty (M ≃ₜ Surface (S g)) := by
  obtain ⟨i,h,_⟩ := Smooth.classify (triangles s)
  rcases i with g | ⟨k,hk⟩
  · exact ⟨g,h⟩
  · exact (excluded n s hk h).elim

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.NoCrosscaps
