import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Flat
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Local
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Raised
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Witness
noncomputable section
open Set Shared Zeros Local
open scoped ContDiff Topology Real

theorem certificate :
    RegularArc (line 0) ∧ RegularArc (arc wave) ∧
    ContDiff ℝ ∞ wave ∧ wave 0 = 0 ∧
    (∀ n, iteratedDeriv n wave 0 = 0) ∧
    (∀ n, Filter.Tendsto (fun x : ℝ => iteratedDeriv n wave x / x) (𝓝[≠] 0) (𝓝 0)) ∧
    line 0 ∩ arc wave = range point ∧
    (line 0 ∩ arc wave).Infinite ∧ IsTotallyDisconnected (line 0 ∩ arc wave) ∧
    (∀ c : ℝ, c ≠ 0 → (line c ∩ arc wave).Finite) ∧
    (∀ (M : Type) [TopologicalSpace M] [T35Space M] [ChartedSpace Plane M] (p : M),
      ∃ a b : Set M, regularIn (chartAt Plane p) a ∧ regularIn (chartAt Plane p) b ∧
        (a ∩ b).Infinite ∧ IsTotallyDisconnected (a ∩ b)) := by
  have h : RegularArc (line 0) := regular _ contDiff_const
  have w := regular _ Flat.smooth
  refine ⟨h,w,Flat.smooth,by simp [wave],Flat.flat,Flat.ratio,points,many.1,many.2,
    Raised.finite,?_⟩
  intro M _ _ _ p
  exact inChart p h w many.1 (by rw [points]; exact countable_range point)
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Witness
