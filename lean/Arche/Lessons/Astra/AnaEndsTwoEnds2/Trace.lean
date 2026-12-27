import Arche.Lessons.Astra.AnaEndsTwoEnds2.TraceKernel

namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Trace

open MeasureTheory Set Filter Topology TraceKernel Real

variable {a b : ℝ}

private theorem positive (ab : a < b) :
    (volume.comap (Subtype.val : Icc a b → ℝ)).IsOpenPosMeasure := by
  constructor
  intro U openU ne
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp openU
  obtain ⟨x,hx⟩ := ne
  have cl : x.val ∈ closure (Ioo a b) := by rw [closure_Ioo ab.ne]; exact x.property
  have pos := (hV.inter isOpen_Ioo).measure_pos volume ((_root_.mem_closure_iff.mp cl) V hV hx)
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply]
  refine ne_of_gt (lt_of_lt_of_le pos (measure_mono ?_))
  exact fun y hy => ⟨⟨y, Ioo_subset_Icc_self hy.2⟩, hy.1, rfl⟩

private theorem measure_finite : IsFiniteMeasure (volume.comap (Subtype.val : Icc a b → ℝ)) := by
  constructor
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply, image_univ,
    Subtype.range_coe]
  exact isCompact_Icc.measure_lt_top

private theorem fromInterval (ab : a < b) (f : ℝ → ℝ) :
    (∫ x : Icc a b, f x ∂(volume.comap (Subtype.val : Icc a b → ℝ))) = ∫ x in a..b, f x := by
  rw [integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ab.le]

private theorem ext (f : Icc a b → ℝ) (c : Continuous f) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ (fun x : Icc a b => g x) = f := by
  let g (x : ℝ) := if h : x ∈ Icc a b then f ⟨x,h⟩ else 0
  have e : (fun x : Icc a b => g x) = f := by funext x; simp only [g, dite_eq_left x.property]
  exact ⟨g, continuousOn_iff_continuous_domRestrict.mpr (by
    change Continuous (fun x : Icc a b => g x)
    rw [e]
    exact c), e⟩

set_option maxHeartbeats 250000 in
theorem kernel {w : ℝ → ℝ} {u : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ} {G : ℝ → ℝ → ℝ}
    (ab : a < b) (cw : ContinuousOn w (Icc a b)) (pw : ∀ x ∈ Icc a b, 0 < w x)
    (cu : ∀ n, ContinuousOn (u n) (Icc a b))
    (cg : ContinuousOn G.uncurry (Icc a b ×ˢ Icc a b)) (divg : Tendsto Λ atTop atTop)
    (orth : ∀ i j, (∫ s in a..b, u i s * w s * u j s) = if i = j then 1 else 0)
    (parseval : ∀ f g : ℝ → ℝ, ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
      HasSum (fun i => (∫ s in a..b, f s * w s * u i s) * (∫ s in a..b, g s * w s * u i s))
        (∫ s in a..b, f s * w s * g s))
    (eig : ∀ x ∈ Icc a b, ∀ i, (∫ s in a..b, G x s * w s * u i s) = u i x / Λ i)
    (lag : ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) → ∀ i,
      (∫ x in a..b, (∫ s in a..b, G x s * w s * f s) * w x * u i x) =
        (∫ s in a..b, f s * w s * u i s) / Λ i) :
    (∀ x ∈ Icc a b, ∀ s ∈ Icc a b, HasSum (fun i => u i x * u i s / Λ i) (G x s) ∧
      Summable (fun i => |u i x * u i s / Λ i|)) ∧
    HasSum (fun i => 1 / Λ i) (∫ x in a..b, G x x * w x) := by
  let := positive ab
  let := measure_finite (a := a) (b := b)
  have D : Data (volume.comap (Subtype.val : Icc a b → ℝ)) (fun x => w x) (fun i x => u i x)
      Λ (fun x s => G x s) := by
    refine ⟨continuousOn_iff_continuous_domRestrict.mp cw, fun x => pw _ x.property,
      fun i => continuousOn_iff_continuous_domRestrict.mp (cu i), ?_, divg, ?_, ?_, ?_, ?_⟩
    · exact cg.comp_continuous
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)) (fun x => ⟨x.1.property, x.2.property⟩)
    · intro i j
      simpa only [← fromInterval ab] using! orth i j
    · intro F H cF cH
      obtain ⟨f,hf,rfl⟩ := ext F cF
      obtain ⟨g,hg,rfl⟩ := ext H cH
      simpa only [← fromInterval ab] using! parseval f g hf hg
    · intro x i
      simpa only [← fromInterval ab] using! eig x x.property i
    · intro F cF i
      obtain ⟨f,hf,rfl⟩ := ext F cF
      simpa only [← fromInterval ab] using! lag f hf i
  refine ⟨fun x hx s hs => series D ⟨x,hx⟩ ⟨s,hs⟩, ?_⟩
  have t := TraceKernel.trace D
  exact (fromInterval ab (fun x => G x x * w x)) ▸ t

theorem basel (trace : HasSum (fun i : ℕ => 1 / (((i:ℝ)+1)^2 * π^2))
    (∫ x : ℝ in 0..1, x * (1-x))) :
    HasSum (fun i : ℕ => 1 / (((i:ℝ)+1)^2 * π^2)) (1 / 6) ∧
    HasSum (fun i : ℕ => 1 / ((i:ℝ)+1)^2) (π^2 / 6) := by
  have integ : (∫ x : ℝ in 0..1, x * (1-x)) = 1 / 6 := by
    simp_rw [show ∀ x : ℝ, x * (1-x) = x - x^2 by intro x; ring]
    rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x => x^2) (continuous_id.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),
      integral_id, integral_pow]
    norm_num
  rw [integ] at trace
  refine ⟨trace, ?_⟩
  convert trace.mul_right (π^2) using 1
  · funext i
    field_simp [pi_pos]
  · ring

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Trace
