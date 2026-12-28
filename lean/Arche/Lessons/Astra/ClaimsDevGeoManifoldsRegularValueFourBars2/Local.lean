import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Local

open Set Filter Topology

private lemma real_image {s : Set ℝ} {x : ℝ} (hs : s ∈ 𝓝 x) {f : ℝ → ℝ}
    (c : ContinuousOn f s) (inj : InjOn f s) : f '' s ∈ 𝓝 (f x) := by
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨a,la,ax⟩ := exists_between hl
  obtain ⟨b,xb,br⟩ := exists_between hr
  have inc : Icc a b ⊆ s := (Icc_subset_Ioo la br).trans sub
  have ab := (ax.trans xb).le
  have hx : x ∈ Icc a b := ⟨ax.le,xb.le⟩
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  have hc := c.mono inc
  refine mem_of_superset ?_ (image_mono (f := f) inc)
  rcases hc.strictMonoOn_of_injOn_Icc' ab (inj.mono inc) with m | m
  · exact mem_of_superset (Icc_mem_nhds (m ha hx ax) (m hx hb xb))
      (intermediate_value_Icc ab hc)
  · exact mem_of_superset (Icc_mem_nhds (m hx hb xb) (m ha hx ax))
      (intermediate_value_Icc' ab hc)

/-- One-dimensional invariance of domain, using a closed interval inside
the source chart whose image stays in one target chart. -/
theorem opened {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℝ X] [ChartedSpace ℝ Y] (f : X → Y) (c : Continuous f)
    (inj : Function.Injective f) : IsOpenMap f := by
  intro s hs
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let a := chartAt ℝ x
  let b := chartAt ℝ (f x)
  have ha : x ∈ a.source := mem_chart_source ℝ x
  have hb : f x ∈ b.source := mem_chart_source ℝ (f x)
  let t := a.target ∩ a.symm ⁻¹' (s ∩ f ⁻¹' b.source)
  have ht : t ∈ 𝓝 (a x) := by
    refine inter_mem (a.open_target.mem_nhds (a.map_source ha)) ?_
    apply (a.symm.continuousAt (a.map_source ha)).preimage_mem_nhds
    rw [a.left_inv ha]
    exact inter_mem (hs.mem_nhds hx) ((b.open_source.preimage c).mem_nhds hb)
  let g := b ∘ f ∘ a.symm
  have cg : ContinuousOn g t :=
    b.continuousOn.comp (c.comp_continuousOn
      (a.symm.continuousOn.mono inter_subset_left)) (fun _ h => h.2.2)
  have ig : InjOn g t := by
    intro u hu v hv e
    exact a.symm.injOn hu.1 hv.1 (inj (b.injOn hu.2.2 hv.2.2 e))
  have him := real_image ht cg ig
  rw [show g (a x) = b (f x) by simp [g,a.left_inv ha]] at him
  have hn := b.symm.image_mem_nhds (b.map_source hb) him
  rw [b.left_inv hb] at hn
  refine mem_of_superset hn ?_
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact ⟨a.symm u,hu.2.1,(b.left_inv hu.2.2).symm⟩

end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Local
