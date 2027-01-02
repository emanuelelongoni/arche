import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Riemann

namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Resize
open Set Filter Arche.Lessons.RiemannSurfaces.Shared
open scoped Topology Manifold ContDiff
set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [CompactSpace X]

lemma smallSurface : Small.{0} X := by
  let U (x : X) := (chartAt ℂ x).source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (chartAt ℂ x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source ℂ x⟩)
  have ss (x : X) : Small.{0} (U x) := by
    apply small_of_injective (f := fun y : U x => chartAt ℂ x y.val)
    exact fun _ _ e => Subtype.ext ((chartAt ℂ x).injOn (Subtype.property _) (Subtype.property _) e)
  have : Small.{0} (s : Set X) := small_of_injective (Fintype.equivFin (s : Set X)).injective
  have su : Small.{0} (⋃ x ∈ s, U x) :=
    small_biUnion.{0} (s : Set X) (fun x _ => U x)
  exact small_univ_iff.mp (small_subset hs)

variable [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X] [T2Space X]

lemma transported {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    letI : ChartedSpace ℂ Y := e.isLocalHomeomorph.chartedSpaceOfRightInverse e.apply_symm_apply
    IsManifold 𝓘(ℂ) ω Y ∧ Holo e := by
  let : ChartedSpace ℂ Y := e.isLocalHomeomorph.chartedSpaceOfRightInverse e.apply_symm_apply
  have ht : ContMDiffTransitions 𝓘(ℂ) ω e := by
    intro x y h
    exact ⟨id,e.injective h,contMDiffAt_id,EventuallyEq.rfl⟩
  have man : IsManifold 𝓘(ℂ) ω Y :=
    e.isLocalHomeomorph.isManifold_of_rightInverse e.apply_symm_apply ht
  refine ⟨man, ?_⟩
  intro x
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (e x)
  have hx := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have target : chartAt ℂ x x ∈ (chartAt ℂ (e x)).target := by
    change chartAt ℂ x x ∈ ((e.isLocalHomeomorph.localInverseAt (e.symm (e x))).trans
      (chartAt ℂ (e.symm (e x)))).target
    simp
  have h := ContMDiffAt.comp x (contMDiffAt_symm_of_mem_maximalAtlas he target)
    (contMDiffAt_of_mem_maximalAtlas hx (mem_chart_source ℂ x))
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  change e y = (e.isLocalHomeomorph.localInverseAt (e.symm (e x))).symm
    ((chartAt ℂ (e.symm (e x))).symm (chartAt ℂ x y))
  simp [(chartAt ℂ x).left_inv hy]

theorem certificate (sep : ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y],
    Riemann.Separation Y) : Riemann.Separation X := by
  have : Small.{0} X := smallSurface
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  let : ChartedSpace ℂ (Shrink.{0} X) :=
    e.isLocalHomeomorph.chartedSpaceOfRightInverse e.apply_symm_apply
  have : T2Space (Shrink.{0} X) := e.t2Space
  have : ConnectedSpace (Shrink.{0} X) := e.connectedSpace_iff.mp inferInstance
  have : CompactSpace (Shrink.{0} X) := e.compactSpace
  have : IsManifold 𝓘(ℂ) ω (Shrink.{0} X) := (transported e).1
  intro x y ne
  obtain ⟨g,hg,diff⟩ := sep _ (e x) (e y) (e.injective.ne ne)
  exact ⟨g ∘ e,hg.comp (transported e).2,diff⟩

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Resize
