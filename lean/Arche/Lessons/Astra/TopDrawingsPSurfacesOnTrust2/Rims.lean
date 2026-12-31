import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Angles
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Rims
noncomputable section
open MeasureTheory Set Filter Metric Real

/-- Select a radius in a chart, testing the squared radius only
on the compact parameter sets where a rim can meet a curve. -/
theorem radius {X ι : Type} [Finite ι] (V : Set X)
    (f : X → ℝ) (γ : ι → ℝ → X) (K : ι → Set ℝ)
    (compact : ∀ i, IsCompact (K i))
    (inside : ∀ i t, γ i t ∈ V → f (γ i t) ∈ Ioo (1:ℝ) 4 → t ∈ Icc (0:ℝ) 1 → t ∈ K i)
    (smooth : ∀ i, ∀ t ∈ K i, DifferentiableAt ℝ (f ∘ γ i) t) :
    ∃ r ∈ Ioo (1:ℝ) 2, ∀ i, ({x ∈ V | f x = r^2} ∩ γ i '' Icc (0:ℝ) 1).Finite := by
  have ae : ∀ᵐ a : ℝ, ∀ i, (K i ∩ (f ∘ γ i) ⁻¹' {a}).Finite :=
    ae_all_iff.mpr fun i => Angles.finite_fibres _ (compact i) _ (smooth i)
  have ex : ∃ a ∈ Ioo (1:ℝ) 4, ∀ i, (K i ∩ (f ∘ γ i) ⁻¹' {a}).Finite := by
    by_contra no
    have hz : volume (Ioo (1:ℝ) 4) = 0 :=
      by
        apply measure_mono_null _ (ae_iff.mp ae)
        intro a ha h
        exact no ⟨a,ha,h⟩
    norm_num [Real.volume_Ioo] at hz
  obtain ⟨a,ha,h⟩ := ex
  have sq := Real.sq_sqrt (show 0 ≤ a by linarith [ha.1])
  refine ⟨√a,⟨by nlinarith [ha.1,Real.sqrt_nonneg a],by nlinarith [ha.2]⟩,?_⟩
  rw [sq]
  intro i
  apply ((h i).image (γ i)).subset
  rintro x ⟨⟨hx,eq⟩,t,ht,rfl⟩
  exact ⟨t,⟨inside i t hx (by rwa [eq]) ht,eq⟩,rfl⟩

theorem inChart {X ι : Type} [TopologicalSpace X] [T2Space X] [Finite ι]
    (e : OpenPartialHomeomorph X ℂ) (he : closedBall (0:ℂ) 2 ⊆ e.target)
    (γ : ι → ℝ → X) (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hd : ∀ i t, t ∈ Icc (0:ℝ) 1 → γ i t ∈ e.source →
      DifferentiableAt ℝ (e ∘ γ i) t) :
    ∃ r ∈ Ioo (1:ℝ) 2, ∀ i, ({x ∈ e.source | ‖e x‖ = r} ∩ γ i '' Icc (0:ℝ) 1).Finite := by
  let B := e.symm '' closedBall (0:ℂ) 2
  have hb : IsCompact B := (isCompact_closedBall _ _).image_of_continuousOn
    (e.symm.continuousOn.mono he)
  let K (i : ι) := Icc (0:ℝ) 1 ∩ γ i ⁻¹' B
  have hk (i) : IsCompact (K i) := isCompact_Icc.of_isClosed_subset
    ((hc i).preimage_isClosed_of_isClosed isClosed_Icc hb.isClosed) inter_subset_left
  have inside (i : ι) (t : ℝ) (hx : γ i t ∈ e.source) (h : ‖e (γ i t)‖^2 ∈ Ioo (1:ℝ) 4)
      (ht : t ∈ Icc (0:ℝ) 1) : t ∈ K i :=
    ⟨ht, _, show e (γ i t) ∈ closedBall (0:ℂ) 2 by
      rw [mem_closedBall,dist_zero_right]; nlinarith [h.2],e.left_inv hx⟩
  have smooth (i) (t) (ht : t ∈ K i) : DifferentiableAt ℝ (fun s => ‖e (γ i s)‖^2) t := by
    obtain ⟨z,hz,eq⟩ := ht.2
    exact (contDiff_norm_sq ℂ (n := 1)).differentiable one_ne_zero |>.differentiableAt.comp t (hd i t ht.1 (eq ▸ e.map_target (he hz)))
  obtain ⟨r,hr,h⟩ := radius e.source (fun x => ‖e x‖^2) γ K hk inside smooth
  exact ⟨r,hr,fun i => (h i).subset fun x hx => ⟨⟨hx.1.1,congrArg (· ^ 2) hx.1.2⟩,hx.2⟩⟩
end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Rims
