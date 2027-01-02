import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Riemann
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Deck
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Realize
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Bridge
open Filter Arche.Lessons.RiemannSurfaces.Shared
open scoped Topology Manifold ContDiff
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Translate the affine chart representation into the Archē sphere atlas. -/
lemma charts (g h : X → OnePoint ℂ) (gc : Continuous g)
    (aff : ∀ u ∈ ({g,h} : Set (X → OnePoint ℂ)), ∀ x, u x ≠ OnePoint.infty → HoloAt u x)
    (pole : ∀ x, g x = OnePoint.infty → h x = ((0:ℂ) : OnePoint ℂ))
    (recip : ∀ x (z : ℂ), g x = z → z ≠ 0 → h x = ((z⁻¹ : ℂ) : OnePoint ℂ)) :
    Holo g := by
  intro x
  by_cases e : g x = OnePoint.infty
  · have ne : h x ≠ OnePoint.infty := by rw [pole x e]; simp
    have he : g x ≠ ((0:ℂ) : OnePoint ℂ) := by rw [e]; simp
    apply ((holo_flip _).comp x (aff h (by simp) x ne)).congr_of_eventuallyEq
    filter_upwards [gc.continuousAt.eventually (isOpen_ne.mem_nhds he)] with y hn
    change g y = flip (h y)
    by_cases a : g y = OnePoint.infty
    · rw [pole y a,flip_zero,a]
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp a
    have nz : z ≠ 0 := fun h0 => hn (hz.symm.trans (congrArg _ h0))
    rw [recip y z hz.symm nz,← flip_coe nz,Arche.Lessons.RiemannSurfaces.Shared.flip_flip,hz]
  · exact aff g (by simp) x e

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Bridge
