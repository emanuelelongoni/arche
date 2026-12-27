import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Groups
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Resize
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Bridge
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Point
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open Filter Arche.Lessons.RiemannSurfaces.Shared
open scoped Topology Manifold ContDiff

attribute [-instance] OnePoint.instChartedSpace OnePoint.instIsManifold in
theorem quoted (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X] :
    Riemann.Separation X := by
  have : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (show (1 : ℕ∞ω) ≤ ω by simp)
  intro x y h
  obtain ⟨g,diff⟩ := exists_apply_ne_apply_of_ne h
  have affine (u : MeromorphicFunction X) (z : X) (hz : u z ≠ OnePoint.infty) :
      HoloAt (⇑u) z := by
    apply ((holo_coe _).comp z (contMDiffAt_finitePart hz)).congr_of_eventuallyEq
    filter_upwards [u.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hz)] with w hw
    exact (coe_finitePart hw).symm
  refine ⟨g,Bridge.charts g (⇑g⁻¹) g.continuous ?_
    (fun _ e => inv_apply_of_eq_infty e) (fun _ _ e ne => inv_apply_of_eq_coe e ne),diff⟩
  rintro u (rfl|hu)
  · exact affine g
  · rw [Set.mem_singleton_iff.mp hu]
    exact affine g⁻¹
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Point
