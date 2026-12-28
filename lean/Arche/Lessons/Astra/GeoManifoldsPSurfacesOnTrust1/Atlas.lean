import Mathlib

noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Atlas

variable {M E : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private lemma smooth (p q : M) :
    ContDiffOn ℝ ∞ ((chartAt E p).symm.trans (chartAt E q))
      ((chartAt E p).symm.trans (chartAt E q)).source := by
  have h := ((contDiffGroupoid ∞ 𝓘(ℝ,E)).compatible
    (chart_mem_atlas E p) (chart_mem_atlas E q)).1
  let e := (chartAt E p).symm.trans (chartAt E q)
  change ContDiffOn ℝ ∞ ((id : E → E) ∘ e ∘ id) (id ⁻¹' e.source ∩ range id) at h
  simpa [e] using h

private lemma changeChart (p q : M) (x : E)
    (hx : x ∈ ((chartAt E p).symm.trans (chartAt E q)).source) :
    ContDiffAt ℝ ∞ ((chartAt E p).symm.trans (chartAt E q)) x ∧
    Function.Injective (fderiv ℝ ((chartAt E p).symm.trans (chartAt E q)) x) := by
  let e := (chartAt E p).symm.trans (chartAt E q)
  have h : ContDiffAt ℝ ∞ e x := (smooth p q).contDiffAt (e.open_source.mem_nhds hx)
  have k : ContDiffAt ℝ ∞ e.symm (e x) :=
    (smooth q p).contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  refine ⟨h, ?_⟩
  have he : e.symm ∘ e =ᶠ[𝓝 x] id :=
    (eventually_mem_set.mpr (e.open_source.mem_nhds hx)).mono fun _ hy => e.left_inv hy
  have hi := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (k.differentiableAt (by simp)) (h.differentiableAt (by simp)), fderiv_id] at hi
  intro u v huv
  have eq := congrArg (fderiv ℝ e.symm (e x)) huv
  change ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) u =
    ((fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x)) v at eq
  rw [hi] at eq
  exact eq

section
variable (bend : ∀ (f : E → E) (x : E), ContDiffAt ℝ ∞ f x →
  Function.Injective (fderiv ℝ f x) → ∃ r : ℝ, 0 < r ∧
    ConvexOn ℝ (Metric.ball x r) (fun y => ‖f y - f x‖^2))

private def patch (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E M] (x : M) (r : ℝ) : Set M :=
  (chartAt E x).source ∩ (chartAt E x) ⁻¹' ball (chartAt E x x) r

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private lemma small (x : M) {s : Set M} (hs : s ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝 (0 : ℝ), patch E x r ⊆ s := by
  let e := chartAt E x
  have hm : e.symm ⁻¹' s ∈ 𝓝 (e x) := by
    rw [← e.symm_map_nhds_eq (mem_chart_source E x)] at hs
    exact hs
  filter_upwards [eventually_ball_subset hm] with r hr y hy
  exact e.left_inv hy.1 ▸ (show e.symm (e y) ∈ s from hr hy.2)

include bend in
private lemma eventuallyConvex (x p : M) (hx : x ∈ (chartAt E p).source) :
    ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r →
      patch E x r ⊆ (chartAt E p).source ∧ Convex ℝ (chartAt E p '' patch E x r) := by
  let e := chartAt E p
  let a := chartAt E x
  let f := e.symm.trans a
  have ha : x ∈ a.source := mem_chart_source E x
  have h₀ : f (e x) = a x := congrArg a (e.left_inv hx)
  have hs : e x ∈ f.source := ⟨e.map_source hx, show e.symm (e x) ∈ a.source by rwa [e.left_inv hx]⟩
  obtain ⟨hc,hi⟩ := changeChart p x (e x) hs
  obtain ⟨ρ,hρ,H⟩ := bend f (e x) hc hi
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (f.open_source.mem_nhds hs) (ball_mem_nhds (e x) hρ))
  have hC := (H.subset (show ball (e x) δ ⊆ ball (e x) ρ from
    fun _ hy => (hd hy).2) (convex_ball _ _))
  have hU := inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds (e x) hδ))
  filter_upwards [small (E := E) x hU] with r hr hpos
  refine ⟨fun _ hy => (hr hy).1, ?_⟩
  have heq : e '' patch E x r =
      {y ∈ ball (e x) δ | ‖f y - f (e x)‖ ^ 2 < r ^ 2} := by
    ext y
    simp only [mem_ofPred_eq, sq_lt_sq₀ dist_nonneg hpos.le, h₀, ← dist_eq_norm]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hze : z ∈ e.source := (hr hz).1
      refine ⟨(hr hz).2, ?_⟩
      change dist (a (e.symm (e z))) (a x) < r
      rw [e.left_inv hze]
      exact hz.2
    · rintro ⟨hy,hdy⟩
      have hys : y ∈ f.source := (hd hy).1
      exact ⟨e.symm y, ⟨hys.2,hdy⟩, e.right_inv hys.1⟩
  exact heq.symm ▸ hC.convex_lt (r^2)

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
private lemma chartInter (e : OpenPartialHomeomorph M E) {S : Set (Set M)} (hs : S.Nonempty)
    (h : ∀ s ∈ S, s ⊆ e.source ∧ Convex ℝ (e '' s)) :
    ⋂₀ S ⊆ e.source ∧ Convex ℝ (e '' ⋂₀ S) := by
  obtain ⟨s,hS⟩ := hs
  refine ⟨(sInter_subset_of_mem hS).trans (h s hS).1, ?_⟩
  have eq : e '' ⋂₀ S = ⋂ u ∈ S, e '' u := by
    refine Subset.antisymm (image_sInter_subset S e) ?_
    intro y hy
    have hy' (u) (hu : u ∈ S) := mem_iInter₂.mp hy u hu
    obtain ⟨x,hx,rfl⟩ := hy' s hS
    refine ⟨x, mem_sInter.mpr ?_, rfl⟩
    intro u hu
    obtain ⟨z,hz,he⟩ := hy' u hu
    exact e.injOn ((h u hu).1 hz) ((h s hS).1 hx) he ▸ hz
  rw [eq]
  exact convex_iInter₂ fun u hu => (h u hu).2

end

variable [T2Space M] [CompactSpace M]

theorem cover {ι : Type} (U : ι → Set M) (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃ i, x ∈ U i)
    (bend : ∀ (f : E → E) (x : E), ContDiffAt ℝ ∞ f x →
      Function.Injective (fderiv ℝ f x) → ∃ r : ℝ, 0 < r ∧
        ConvexOn ℝ (Metric.ball x r) (fun y => ‖f y - f x‖^2)) :
    ∃ V : Finset (Set M), (∀ v ∈ V, IsOpen v ∧ ∃ i, v ⊆ U i) ∧
      (∀ x, ∃ v ∈ V, x ∈ v) ∧ ∀ S : Set (Set M), S ⊆ (V : Set (Set M)) →
      S.Nonempty → (⋂₀ S).Nonempty →
      ∃ p : M, (⋂₀ S) ⊆ (chartAt E p).source ∧ Convex ℝ (chartAt E p '' (⋂₀ S)) := by
  classical
  choose A hA closedA subA using fun p : M =>
    exists_mem_nhds_isClosed_subset ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  obtain ⟨J, -, hJ⟩ := isCompact_univ.elim_nhds_subcover (fun p => interior (A p))
    (fun p _ => interior_mem_nhds.mpr (hA p))
  have aux (x : M) : ∃ v : Set M, x ∈ v ∧ (IsOpen v ∧ ∃ i, v ⊆ U i) ∧
      (∃ j ∈ J, v ⊆ A j) ∧
      ∀ j ∈ J, (v ∩ A j).Nonempty → v ⊆ (chartAt E j).source ∧ Convex ℝ (chartAt E j '' v) := by
    obtain ⟨i,hi⟩ := hu x
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
    have hU := inter_mem ((ho i).mem_nhds hi) (mem_interior_iff_mem_nhds.mp hx)
    have hall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ l ∈ J, 0 < r → (patch E x r ∩ A l).Nonempty →
        patch E x r ⊆ (chartAt E l).source ∧ Convex ℝ (chartAt E l '' patch E x r) := by
      refine (eventually_all_finset J).mpr ?_
      intro l _
      by_cases hxl : x ∈ A l
      · filter_upwards [eventuallyConvex bend x l (subA l hxl)] with r hr hpos _
        exact hr hpos
      · filter_upwards [small (E := E) x ((closedA l).isOpen_compl.mem_nhds hxl)] with r hr _
        rintro ⟨z,hz,ha⟩
        exact (hr hz ha).elim
    have hel : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ patch E x r ⊆ U i ∩ A j ∧
        ∀ l ∈ J, 0 < r → (patch E x r ∩ A l).Nonempty →
        patch E x r ⊆ (chartAt E l).source ∧ Convex ℝ (chartAt E l '' patch E x r) :=
      (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and (((small (E := E) x hU).and hall).filter_mono nhdsWithin_le_nhds)
    obtain ⟨r,hr,hsub,hall⟩ := hel.exists
    exact ⟨patch E x r, ⟨mem_chart_source E x, mem_ball_self hr⟩,
      ⟨(chartAt E x).isOpen_inter_preimage isOpen_ball, i, hsub.trans inter_subset_left⟩,
      ⟨j,hj,hsub.trans inter_subset_right⟩, fun l hl => hall l hl hr⟩
  choose v hv hvU hvJ hvC using aux
  obtain ⟨K, -, hK⟩ := isCompact_univ.elim_nhds_subcover v (fun x _ => (hvU x).1.mem_nhds (hv x))
  refine ⟨K.image v, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
    exact hvU x
  · intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hK (mem_univ x))
    exact ⟨v y, Finset.mem_image_of_mem _ hy, hxy⟩
  · intro S hS hs hne
    obtain ⟨x,hx⟩ := hne
    obtain ⟨s,h⟩ := hs
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (hS h)
    obtain ⟨j,hj,hvA⟩ := hvJ y
    refine ⟨j,chartInter _ ⟨_,h⟩ ?_⟩
    intro u hu
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (hS hu)
    exact hvC z j hj ⟨x,mem_sInter.mp hx _ hu,hvA (mem_sInter.mp hx _ h)⟩

end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Atlas
