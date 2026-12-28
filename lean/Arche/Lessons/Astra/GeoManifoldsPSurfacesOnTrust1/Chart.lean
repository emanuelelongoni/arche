import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Star
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Chart
noncomputable section
open Set TopologicalSpace
open scoped ContDiff Manifold
variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem disc (W : Opens M) (p : M) (hw : (W : Set M).Nonempty)
    (hs : (W : Set M) ⊆ (chartAt E p).source)
    (hc : Convex ℝ (chartAt E p '' (W : Set M))) :
    Nonempty (W ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E) := by
  let e := chartAt E p
  obtain ⟨F,G,hf,hg,he⟩ := (Star.certificate _ (e.isOpen_image_of_subset_source W.isOpen hs)).2
    (hw.image e) hc
  have inv (y : E) : e.symm (G y) ∈ W ∧ G y ∈ e.target := by
    obtain ⟨x,hx,hxy⟩ := (he y).1
    rw [← hxy, e.left_inv (hs hx)]
    exact ⟨hx,e.map_source (hs hx)⟩
  let g : E → W := fun y => ⟨e.symm (G y), (inv y).1⟩
  refine ⟨{ toFun := fun x => F (e x)
            invFun := g
            left_inv := ?_
            right_inv := ?_
            contMDiff_toFun := ?_
            contMDiff_invFun := ?_ }⟩
  · intro x
    apply Subtype.ext
    change e.symm (G (F (e x))) = x
    rw [(hf _ (mem_image_of_mem e x.property)).2, e.left_inv (hs x.property)]
  · intro y
    change F (e (e.symm (G y))) = y
    rw [e.right_inv (inv y).2, (he y).2]
  · intro x
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e x.val :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (hs x.property))
    exact contMDiffAt_subtype_iff.mpr
      (((hf _ (mem_image_of_mem e x.property)).1.contMDiffAt).comp x.val h)
  · apply (ContMDiff.subtypeVal_comp_iff W g).mp
    intro y
    have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm (G y) :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (inv y).2)
    exact h.comp y (hg.contDiffAt.contMDiffAt)
end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Chart
