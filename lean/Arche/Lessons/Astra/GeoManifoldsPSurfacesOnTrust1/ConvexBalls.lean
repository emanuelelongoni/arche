import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Components
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Geodesic
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.MetricBalls
import Arche.Lessons.Manifolds.Whitney
import Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Balls
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-! The good cover by geodesic balls on a Whitney-embedded manifold. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.ConvexBalls
open Set TopologicalSpace
open scoped ContDiff Manifold ENNReal
open Cover

open Bundle Manifold
open Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1
open Arche.Lessons.Manifolds

section
variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]

/-- Step 3. Use (a) for finite intersections, (b) with the centre itself
and (c) inside any one of the larger balls. -/
lemma riemannian (U : Set (Set M)) (ho : ∀ u ∈ U, IsOpen u) (hu : ⋃₀ U = univ) :
    Good (M := M) E U := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ,E)) (n := ∞) (F := E) (V := fun x : M => TangentSpace 𝓘(ℝ,E) x)
  obtain ⟨inter, small⟩ := Balls.certificate (I := 𝓘(ℝ,E)) (M := M)
  refine Geodesic.step (Balls.ConvexSet 𝓘(ℝ,E)) inter ?_ ?_ U ho hu
  · intro x
    obtain ⟨R, hr, convex, coords⟩ := small x
    refine ⟨ENNReal.ofReal R, ENNReal.ofReal_pos.mpr hr, ?_, ?_⟩
    · intro r h rR
      have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top rR
      have e : Metric.eball x r = Metric.ball x r.toReal := by
        rw [← Metric.eball_ofReal, ENNReal.ofReal_toReal fin]
      rw [e]
      exact convex x (Metric.mem_ball_self hr) _ (ENNReal.toReal_pos h.ne' fin)
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top rR).trans_eq (ENNReal.toReal_ofReal hr.le))
    · intro W hw hC sub
      rw [Metric.eball_ofReal] at sub
      exact MetricBalls.diffeo W (coords _ hw hC sub)
  · intro x R V pos cv
    refine MetricBalls.shrink (E := E) pos ?_
    intro y hy
    obtain ⟨c, sm, best, _⟩ := cv.2 x (Metric.mem_eball_self pos) y hy
    exact ⟨c, sm, best.2⟩

end

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]

/-- Step 2. Take the inner product of the images of two tangent vectors
under the derivative of the Whitney embedding. Its Riemannian distance
is finite on a connected component and induces the original topology. -/
lemma connected [ConnectedSpace M] (U : Set (Set M)) (ho : ∀ u ∈ U, IsOpen u)
    (hu : ⋃₀ U = univ) : Good (M := M) E U := by
  obtain ⟨f, hf, inj, _⟩ := (Whitney.whitney (M := M) 𝓘(ℝ,E)).1
  have hv (x : M) : Function.Injective (mvfderiv 𝓘(ℝ,E) f x) :=
    (NormedSpace.fromTangentSpace (f x)).injective.comp (inj x)
  let g := TauCeti.inducedRiemannianMetric (n := ∞) f hf hv
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ,E) x) :=
    ⟨⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩⟩
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ,E)) (n := ∞) (F := E) (V := fun x : M => TangentSpace 𝓘(ℝ,E) x)
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ,E) M
  exact riemannian U ho hu

/-- Step 1. Take the union of the covers of the compact open components.
This includes the empty manifold, with the empty cover. -/
lemma refinement (U : Set (Set M)) (ho : ∀ u ∈ U, IsOpen u) (hu : ⋃₀ U = univ) :
    Good (M := M) E U := by
  refine Components.reduce ho hu ?_
  intro C _ _
  exact connected (M := C) (E := E)

theorem certificate : Good (M := M) E {univ} ∧
    ∀ U : Set (Set M), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ → Good E U :=
  ⟨refinement _ (by simp) (by simp), refinement⟩

end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.ConvexBalls
