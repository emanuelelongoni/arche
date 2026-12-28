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
    simp only [mem_ofPred_eq, sq_lt_sq₀ (norm_nonneg _) hpos.le, h₀, ← dist_eq_norm]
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

