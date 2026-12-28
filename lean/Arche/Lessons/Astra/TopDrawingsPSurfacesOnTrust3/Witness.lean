import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Flat
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Local
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Raised
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.FixedPair
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Witness
noncomputable section
open Set Shared Zeros Local
open scoped ContDiff Topology Real

universe u v w

theorem certificate :
    RegularArc (line 0) ∧ RegularArc (arc wave) ∧
    ContDiff ℝ ∞ wave ∧ wave 0 = 0 ∧
    (∀ n, ∃ p q, iteratedDeriv n wave = Flat.term p q) ∧
    (∀ n, iteratedDeriv n wave 0 = 0) ∧
    (∀ n, Filter.Tendsto (fun x : ℝ => iteratedDeriv n wave x / x) (𝓝[≠] 0) (𝓝 0)) ∧
    line 0 ∩ arc wave = range point ∧ point 0 = (0,0) ∧
    (line 0 ∩ arc wave).Infinite ∧ IsTotallyDisconnected (line 0 ∩ arc wave) ∧
    (¬ HasArc (line 0 ∩ arc wave)) ∧
    (∀ x : ℝ, x ≠ 0 → deriv wave x =
      Real.exp (-1/x^2) * (1/x)^2 * (2*(1/x)*Real.sin (1/x) - Real.cos (1/x))) ∧
    (∀ x : ℝ, x ≠ 0 → deriv wave x = 0 →
      Real.cos (1/x) ≠ 0 ∧ Real.tan (1/x) = 1/(2*(1/x))) ∧
    (∀ δ : ℝ, 0 < δ → {x : ℝ | δ ≤ |x| ∧ deriv wave x = 0}.Finite) ∧
    (∀ a b : ℝ, a ≤ b → (∀ t ∈ Ioo a b, deriv wave t ≠ 0) →
      StrictMonoOn wave (Icc a b) ∨ StrictAntiOn wave (Icc a b)) ∧
    (∀ c : ℝ, c ≠ 0 → ∃ δ ∈ Ioo (0:ℝ) 1, Real.exp (-1/δ^2) < |c| ∧
      ∀ x : ℝ, |x| ≤ δ → |wave x| < |c|) ∧
    (∀ c : ℝ, c ≠ 0 → (line c ∩ arc wave).Finite) ∧
    (∀ (M : Type w) [TopologicalSpace M] [ChartedSpace Plane M] (p : M),
      ∃ a b : Set M, regularIn (chartAt Plane p) a ∧ regularIn (chartAt Plane p) b ∧
        (a ∩ b).Infinite ∧ IsTotallyDisconnected (a ∩ b) ∧ ¬ HasArc (a ∩ b)) ∧
    FixedPair.ForSurfaces.{u,v,w} := by
  have h : RegularArc (line 0) := regular _ contDiff_const
  have w := regular _ Flat.smooth
  refine ⟨h,w,Flat.smooth,by simp [wave],Flat.formula,Flat.flat,Flat.ratio,
    points,by simp [point],many.1,many.2,noArc many.2,Raised.slope,Raised.critical,Raised.critical_finite,
    fun _ _ hab h => Raised.between hab h,Raised.cutoff,Raised.finite,?_,FixedPair.cited⟩
  intro M _ _ p
  obtain ⟨a,b,ra,rb,hi,ht⟩ := inChart p h w many.1 (by rw [points]; exact countable_range point)
  exact ⟨a,b,ra,rb,hi,ht,noArc ht⟩
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Witness
