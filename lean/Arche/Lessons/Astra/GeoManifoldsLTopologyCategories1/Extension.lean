import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.SmoothSingular.Basic

namespace Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Extension

open Set Topology TauCeti CategoryTheory Opposite
open scoped Manifold ContDiff

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ F] in
/-- At points of the closed set the only permitted value is the prescribed one.
Off the set there is no constraint, so a partition of unity glues the local extensions. -/
lemma vector {s : Set E} (hs : IsClosed s) {f : s → F}
    (hf : ContMDiffOnSubset 𝓘(ℝ, F) ∞ f) :
    ∃ g : E → F, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g ∧ ∀ x : s, g x = f x := by
  let t (x : E) : Set F := {v | ∀ h : x ∈ s, v = f ⟨x,h⟩}
  have convex (x : E) : Convex ℝ (t x) := by
    intro u hu v hv a b _ _ hab h
    rw [hu h, hv h, ← add_smul, hab, one_smul]
  have loc (x : E) : ∃ U ∈ 𝓝 x, ∃ g : E → F,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ s
    · obtain ⟨U,hU,g,hg,he⟩ := (contMDiffOnSubset_def.mp hf) ⟨x,hx⟩
      exact ⟨U,hU,g,hg,fun y hy h => he ⟨y,h⟩ hy⟩
    · exact ⟨sᶜ, hs.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun _ hy h => (hy h).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E)
    (n := ⊤) convex loc
  exact ⟨g,g.contMDiff,fun x => hg x x.property⟩

/-- Near the compact image, pass to Euclidean coordinates with a smooth retraction.
Only on the preimage of the retraction domain do we need the extension to be smooth. -/
theorem extension {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) (f : s → M) :
    ContMDiffOnSubset I ∞ f ↔
      ∃ U : Set E, IsOpen U ∧ s ⊆ U ∧ ∃ g : E → M,
        ContMDiffOn 𝓘(ℝ, E) I ∞ g U ∧ ∀ x : s, g x = f x := by
  constructor
  · intro hf
    have : CompactSpace s := isCompact_iff_compactSpace.mp hs
    have : Nonempty s := hne.to_subtype
    obtain ⟨W,_,hW,n,Φ,hΦ,V,hV,hΦV,R,hR,_,hRΦ⟩ :=
      (isCompact_range hf.continuous).exists_euclidean_retraction (I := I) (range_nonempty f)
    obtain ⟨g,hg,he⟩ := vector hs.isClosed (hΦ.comp_contMDiffOnSubset hf)
    have mem (x : s) : f x ∈ W := hW (mem_range_self x)
    refine ⟨g ⁻¹' V,hV.preimage hg.continuous,?_,R ∘ g,
      hR.comp hg.contMDiffOn (fun _ h => h),?_⟩
    · intro x hx
      change g (⟨x,hx⟩ : s) ∈ V
      rw [he]
      exact hΦV (mem_image_of_mem Φ (mem ⟨x,hx⟩))
    · intro x
      rw [Function.comp_apply,he]
      exact hRΦ _ (mem x)
  · rintro ⟨U,hU,hsU,g,hg,he⟩
    exact contMDiffOnSubset_def.mpr fun x =>
      ⟨U,hU.mem_nhds (hsU x.property),g,hg,fun y _ => he y⟩

/-- The smooth subcomplex agrees simplex by simplex with the neighbourhood definition. -/
theorem simplex {k : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (TopCat.of M)).obj k) :
    σ ∈ (smoothSingularSubcomplex I M).obj k ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin k.unop.len)), IsOpen U ∧ fullSimplex k.unop.len ⊆ U ∧
      ∃ g : EuclideanSpace ℝ (Fin k.unop.len) → M,
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k.unop.len)) I ∞ g U ∧
        ∀ x : fullSimplex k.unop.len, g x =
          (TopCat.of M).toSSetObjEquiv k σ (fullSimplexEquivStdSimplex _ x) := by
  rw [mem_smoothSingularSubcomplex_iff]
  exact extension (isCompact_fullSimplex _) ((nonempty_interior_fullSimplex _).mono
    interior_subset) _

end Arche.Lessons.Astra.GeoManifoldsLTopologyCategories1.Extension
