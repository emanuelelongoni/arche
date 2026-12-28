import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Chart
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Bend
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Atlas
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Cover
noncomputable section
open Set TopologicalSpace
open scoped ContDiff Manifold
variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

variable [CompactSpace M] [T2Space M]

/-- Open sets in a finite refinement, with smooth Euclidean models
for every inhabited intersection of a nonempty subfamily. -/
def Good (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E M]
    (U : Set (Set M)) : Prop :=
  ∃ V : Finset (Set M), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧
    (∀ x, ∃ v ∈ V, x ∈ v) ∧
    ∀ S : Set (Set M), S ⊆ (V : Set (Set M)) → S.Nonempty → (⋂₀ S).Nonempty →
      ∃ W : Opens M, (W : Set M) = ⋂₀ S ∧ Nonempty (W ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E)

lemma refineCover (U : Set (Set M)) (ho : ∀ u ∈ U, IsOpen u)
    (hu : ⋃₀ U = univ) : Good (M := M) E U := by
  have h (x : M) : ∃ i : U, x ∈ i.val := by
    obtain ⟨u,hu',hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ U by rw [hu]; trivial)
    exact ⟨⟨u,hu'⟩,hx⟩
  obtain ⟨V,hV,hc,hi⟩ := Atlas.cover (E := E) (fun i : U => i.val)
    (fun i => ho _ i.property) h Bend.convex
  refine ⟨V,?_,hc,?_⟩
  · intro v hv
    obtain ⟨o,⟨u,hu'⟩,sub⟩ := hV v hv
    exact ⟨o,u,hu',sub⟩
  · intro S hs hn he
    have op := (V.finite_toSet.subset hs).isOpen_sInter (fun s h => (hV s (hs h)).1)
    obtain ⟨p,hp,cv⟩ := hi S hs hn he
    exact ⟨⟨_,op⟩,rfl,Chart.disc ⟨_,op⟩ p he hp cv⟩

theorem certificate : Good (M := M) E {univ} ∧
    ∀ U : Set (Set M), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ → Good E U :=
  ⟨refineCover _ (by simp) (by simp),refineCover⟩
end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Cover
