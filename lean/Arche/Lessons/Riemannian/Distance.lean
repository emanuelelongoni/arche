import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic

/-!
# The distance of a Riemannian manifold defines its topology

The distance is the infimum of the lengths of piecewise smooth curves. The proof compares the
length of a curve with its ordinary length in a chart.
-/

open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace Arche.Lessons.Riemannian.Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
/-- `IsCurve E c a b`: the map `c` is a curve on `[a, b]`. There is a finite subdivision
`a = t₀ ≤ ⋯ ≤ tₘ = b` such that `c` is smooth on each `[tᵢ, tᵢ₊₁]`, up to the ends. The definition
adds one interval after the other. Continuity on `[a, b]` follows, see `IsCurve.continuousOn`. -/
inductive IsCurve (c : ℝ → M) (a : ℝ) : ℝ → Prop
  | start : IsCurve c a a
  | step {b d : ℝ} : IsCurve c a b → b ≤ d →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (Icc b d) → IsCurve c a d

namespace IsCurve

variable {c c' : ℝ → M} {a b d : ℝ}

theorem le (h : IsCurve E c a b) : a ≤ b := by
  induction h with
  | start => exact le_rfl
  | step _ hbd _ ih => exact ih.trans hbd

theorem continuousOn (h : IsCurve E c a b) : ContinuousOn c (Icc a b) := by
  induction h with
  | start => simp
  | step h hbd hs ih =>
    rw [← Icc_union_Icc_eq_Icc h.le hbd]
    exact ih.union_of_isClosed hs.continuousOn isClosed_Icc isClosed_Icc

theorem trans (h : IsCurve E c a b) (h' : IsCurve E c b d) : IsCurve E c a d := by
  induction h' with
  | start => exact h
  | step _ hbd hs ih => exact ih.step hbd hs

theorem congr (h : IsCurve E c a b) (e : EqOn c' c (Icc a b)) : IsCurve E c' a b := by
  induction h with
  | start => exact .start
  | step h hbd hs ih =>
    exact (ih (e.mono (Icc_subset_Icc_right hbd))).step hbd
      (hs.congr (e.mono (Icc_subset_Icc_left h.le)))

/-- A curve can be run through later. -/
theorem shift (h : IsCurve E c a b) (s : ℝ) :
    IsCurve E (fun t => c (t - s)) (a + s) (b + s) := by
  induction h with
  | start => exact .start
  | step h hbd hs ih =>
    refine ih.step (by linarith) (hs.comp (f := fun t : ℝ => t - s) ?_ ?_)
    · exact (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffOn
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A curve can be run through backwards. -/
theorem reverse (h : IsCurve E c a b) : IsCurve E (fun t => c (-t)) (-b) (-a) := by
  induction h with
  | start => exact .start
  | step h hbd hs ih =>
    refine IsCurve.trans (.step .start (by linarith) (hs.comp (f := fun t : ℝ => -t) ?_ ?_)) ih
    · exact (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffOn
    · intro t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

end IsCurve

variable [IsManifold 𝓘(ℝ, E) ∞ M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- The length `∫ₐᵇ |c'(t)| dt` of a curve, as a number in `[0, ∞]`. -/
abbrev length (c : ℝ → M) (a b : ℝ) : ℝ≥0∞ := pathELength 𝓘(ℝ, E) c a b

variable (E) in
/-- The Riemannian distance: the infimum of the lengths of all curves from `p` to `q`. -/
def dist (p q : M) : ℝ≥0∞ :=
  ⨅ (c : ℝ → M) (a : ℝ) (b : ℝ) (_ : IsCurve E c a b) (_ : c a = p) (_ : c b = q),
    length (E := E) c a b

theorem dist_le {c : ℝ → M} {a b : ℝ} (h : IsCurve E c a b) :
    dist E (c a) (c b) ≤ length (E := E) c a b :=
  iInf_le_of_le c <| iInf_le_of_le a <| iInf_le_of_le b <| iInf_le_of_le h <|
    iInf_le_of_le rfl <| iInf_le _ rfl

theorem exists_curve {p q : M} {r : ℝ≥0∞} (h : dist E p q < r) :
    ∃ c a b, IsCurve E c a b ∧ c a = p ∧ c b = q ∧ length (E := E) c a b < r := by
  simpa only [dist, iInf_lt_iff, exists_prop] using h

theorem le_dist {p q : M} {r : ℝ≥0∞}
    (h : ∀ c a b, IsCurve E c a b → c a = p → c b = q → r ≤ length (E := E) c a b) :
    r ≤ dist E p q := by
  simp only [dist, le_iInf_iff]
  exact h

/-! ### Step 1: two constants -/

/-- The vector of `T_q M` with the components `v` in the chart at `p`. -/
abbrev vec (p q : M) (v : E) : TangentSpace 𝓘(ℝ, E) q :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q v

/-- The points of the chart at `p` with `|x| ≤ r`. -/
def closedBall (p : M) (r : ℝ) : Set M :=
  (chartAt E p).source ∩ chartAt E p ⁻¹' Metric.closedBall (chartAt E p p) r

/-- The points of the chart at `p` with `|x| < s`. -/
def ball (p : M) (s : ℝ) : Set M :=
  (chartAt E p).source ∩ chartAt E p ⁻¹' Metric.ball (chartAt E p p) s

theorem isOpen_ball (p : M) (s : ℝ) : IsOpen (ball (E := E) p s) :=
  (chartAt E p).isOpen_inter_preimage Metric.isOpen_ball

theorem isCompact_closedBall [ProperSpace E] {p : M} {r : ℝ}
    (hr : Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).target) :
    IsCompact (closedBall (E := E) p r) := by
  have := (ProperSpace.isCompact_closedBall (chartAt E p p) r).image_of_continuousOn
    ((chartAt E p).continuousOn_symm.mono hr)
  rwa [(chartAt E p).symm_image_eq_source_inter_preimage hr] at this

theorem ball_mem_nhds {p : M} {s : ℝ} (hs : 0 < s) : ball (E := E) p s ∈ 𝓝 p :=
  (isOpen_ball p s).mem_nhds ⟨mem_chart_source E p, Metric.mem_ball_self hs⟩

/-- A small closed ball around the image of `p` lies in the image of the chart. -/
theorem exists_ball (p : M) :
    ∃ r > 0, Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).target :=
  Metric.nhds_basis_closedBall.mem_iff.mp (chart_target_mem_nhds E p)

/-- The sets `|x| < s` get into every neighbourhood of `p`. -/
theorem exists_ball_subset {p : M} {r : ℝ} (hr0 : 0 < r) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ s, 0 < s ∧ s ≤ r ∧ ball (E := E) p s ⊆ U := by
  have h : (chartAt E p).symm ⁻¹' U ∈ 𝓝 (chartAt E p p) :=
    (chartAt E p).continuousAt_symm (mem_chart_target E p) |>.preimage_mem_nhds
      (by rwa [(chartAt E p).left_inv (mem_chart_source E p)])
  obtain ⟨s, hs0, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min s r, lt_min hs0 hr0, min_le_right _ _, fun q hq => ?_⟩
  have := hs (Metric.ball_subset_ball (min_le_left _ _) hq.2)
  rwa [mem_preimage, (chartAt E p).left_inv hq.1] at this

variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

theorem continuousOn_norm_vec (p : M) :
    ContinuousOn (fun z : M × E => ‖vec p z.1 z.2‖) ((chartAt E p).source ×ˢ univ) := by
  have h : ContinuousOn (fun z : M × E =>
      (⟨z.1, vec p z.1 z.2⟩ : TotalSpace E (TangentSpace 𝓘(ℝ, E) : M → Type _)))
      ((chartAt E p).source ×ˢ univ) :=
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousOn_symm.congr fun z hz => by
      rw [vec, Bundle.Trivialization.symmL_apply]
      exact hz.1
  have h' := (h.inner_bundle h).sqrt
  refine h'.congr fun z _ => ?_
  exact norm_eq_sqrt_real_inner _

theorem step1 [ProperSpace E] {p : M} {r : ℝ}
    (hr : Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).target) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ q ∈ closedBall (E := E) p r, ∀ v : E,
      l * ‖v‖ ≤ ‖vec p q v‖ ∧ ‖vec p q v‖ ≤ L * ‖v‖ := by
  have hK : IsCompact (closedBall (E := E) p r ×ˢ Metric.sphere (0 : E) 1) :=
    (isCompact_closedBall hr).prod (isCompact_sphere 0 1)
  have hc : ContinuousOn (fun z : M × E => ‖vec p z.1 z.2‖)
      (closedBall (E := E) p r ×ˢ Metric.sphere (0 : E) 1) :=
    (continuousOn_norm_vec p).mono (prod_mono inter_subset_left (subset_univ _))
  -- the function is positive on the compact set
  have hpos : ∀ z ∈ closedBall (E := E) p r ×ˢ Metric.sphere (0 : E) 1,
      0 < ‖vec p z.1 z.2‖ := by
    rintro ⟨q, v⟩ ⟨hq, hv⟩
    refine norm_pos_iff.mpr fun h0 => ?_
    have := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt_symmL
      (R := ℝ) (b := q) hq.1 v
    change vec p q v = 0 at h0
    change _ = _ at this
    rw [show (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q v = 0 from h0,
      map_zero] at this
    simp [← this] at hv
  obtain ⟨l, hl, hl'⟩ := hK.exists_forall_le' hc hpos
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨l, max l L, hl, le_max_left _ _, fun q hq v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [vec]
  -- both sides are homogeneous
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : (q, ‖v‖⁻¹ • v) ∈ closedBall (E := E) p r ×ˢ Metric.sphere (0 : E) 1 :=
    ⟨hq, by simp [norm_smul, hv'.ne']⟩
  have e : ‖vec p q v‖ = ‖vec p q (‖v‖⁻¹ • v)‖ * ‖v‖ := by
    rw [vec, vec, map_smul, norm_smul, norm_inv, norm_norm]
    field_simp
  have h₁ := hl' _ hu
  have h₂ := hL _ hu
  rw [norm_norm] at h₂
  rw [e]
  exact ⟨by gcongr, by gcongr; exact h₂.trans (le_max_right _ _)⟩

/-! ### Step 2: balls and distances -/

/-- The derivative of a curve is the vector whose components are the derivatives of the
components. -/
theorem mfderivWithin_eq_vec {c : ℝ → M} {p : M} {b d t : ℝ} (hbd : b < d)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (Icc b d)) (ht : t ∈ Icc b d)
    (hp : c t ∈ (chartAt E p).source) :
    mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc b d) t 1 =
      vec p (c t) (derivWithin (extChartAt 𝓘(ℝ, E) p ∘ c) (Icc b d) t) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc b d) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hbd t ht)
  have h₁ : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p ∘ c) (Icc b d) t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) (c t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc b d) t) :=
    mfderiv_comp_mfderivWithin (x := t) (mdifferentiableAt_extChartAt hp)
      (hc.mdifferentiableOn (by simp) t ht) hu
  have h₂ : derivWithin (extChartAt 𝓘(ℝ, E) p ∘ c) (Icc b d) t =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearMapAt ℝ (c t)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc b d) t 1) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hp, ← fderivWithin_derivWithin]
    have h := congr($h₁ 1)
    rw [mfderivWithin_eq_fderivWithin] at h
    exact h
  rw [h₂]
  exact ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL_continuousLinearMapAt
    (R := ℝ) (b := c t) hp _).symm

/-- While a smooth curve stays in the chart its length is at least `l` times the ordinary
length, so at least `l` times the ordinary distance of its ends. -/
theorem lower_piece {p : M} {r l : ℝ} (hl0 : 0 < l)
    (hl : ∀ q ∈ closedBall (E := E) p r, ∀ v : E, l * ‖v‖ ≤ ‖vec p q v‖)
    {c : ℝ → M} {b d : ℝ} (hbd : b ≤ d)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (Icc b d))
    (hm : MapsTo c (Icc b d) (closedBall (E := E) p r)) :
    ENNReal.ofReal l * ‖chartAt E p (c d) - chartAt E p (c b)‖ₑ ≤ length (E := E) c b d := by
  rcases hbd.eq_or_lt with rfl | hlt
  · simp
  set u : ℝ → E := extChartAt 𝓘(ℝ, E) p ∘ c with hu
  have hus : ContDiffOn ℝ 1 u (Icc b d) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_extChartAt (n := 1)).comp (hc.of_le (by simp)) fun t ht => (hm ht).1
  calc ENNReal.ofReal l * ‖chartAt E p (c d) - chartAt E p (c b)‖ₑ
      ≤ ENNReal.ofReal l * ∫⁻ t in Icc b d, ‖derivWithin u (Icc b d) t‖ₑ := by
        gcongr
        exact eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hus hbd
    _ = ∫⁻ t in Icc b d, ENNReal.ofReal l * ‖derivWithin u (Icc b d) t‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ t in Icc b d, ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc b d) t 1‖ₑ := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [mfderivWithin_eq_vec hlt hc ht (hm ht).1, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul hl0.le]
        exact ENNReal.ofReal_le_ofReal (hl _ (hm ht) _)
    _ = length (E := E) c b d := (pathELength_eq_lintegral_mfderivWithin_Icc).symm

/-- The same for a curve with corners, up to any time `s`. -/
theorem lower_curve {p : M} {r l : ℝ} (hl0 : 0 < l)
    (hl : ∀ q ∈ closedBall (E := E) p r, ∀ v : E, l * ‖v‖ ≤ ‖vec p q v‖)
    {c : ℝ → M} {a b : ℝ} (hc : IsCurve E c a b) :
    ∀ s ∈ Icc a b, MapsTo c (Icc a s) (closedBall (E := E) p r) →
      ENNReal.ofReal l * ‖chartAt E p (c s) - chartAt E p (c a)‖ₑ ≤
        length (E := E) c a s := by
  induction hc with
  | start =>
    intro s hs _
    rw [Icc_self, mem_singleton_iff] at hs
    simp [hs]
  | @step b d h hbd hs ih =>
    intro s hsd hm
    rcases le_total s b with hsb | hbs
    · exact ih s ⟨hsd.1, hsb⟩ hm
    have h₁ := ih b ⟨h.le, le_rfl⟩ (hm.mono_left (Icc_subset_Icc_right hbs))
    have h₂ := lower_piece hl0 hl hbs (hs.mono (Icc_subset_Icc_right hsd.2))
      (hm.mono_left (Icc_subset_Icc_left h.le))
    rw [length, ← pathELength_add h.le hbs]
    refine le_trans ?_ (add_le_add h₁ h₂)
    rw [← mul_add, add_comm]
    gcongr
    calc _ = ‖(chartAt E p (c s) - chartAt E p (c b)) +
          (chartAt E p (c b) - chartAt E p (c a))‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ _ := eNorm_add_le _ _

/-- A curve that begins at `p` and does not stay in `|x| < s` has a length of at least `l s`:
look at the first time with `|x| = s`. This uses that `M` is Hausdorff. -/
theorem lower_leaving [ProperSpace E] [T2Space M] {p : M} {r l s : ℝ} (hl0 : 0 < l)
    (hr : Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).target)
    (hl : ∀ q ∈ closedBall (E := E) p r, ∀ v : E, l * ‖v‖ ≤ ‖vec p q v‖)
    (hs0 : 0 < s) (hsr : s ≤ r) {c : ℝ → M} {a b : ℝ} (hc : IsCurve E c a b) (hca : c a = p)
    (hleave : ∃ t ∈ Icc a b, c t ∉ ball (E := E) p s) :
    ENNReal.ofReal (l * s) ≤ length (E := E) c a b := by
  -- the first time outside of the open ball
  set T : Set ℝ := Icc a b ∩ c ⁻¹' (ball (E := E) p s)ᶜ with hT
  have hTc : IsCompact T := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_ball p s).isClosed_compl
  obtain ⟨t, ⟨htab, htout⟩, htmin⟩ := hTc.exists_isLeast hleave
  have hin : ∀ x ∈ Ico a t, c x ∈ ball (E := E) p s := by
    intro x hx
    by_contra hx'
    exact absurd (htmin ⟨⟨hx.1, hx.2.le.trans htab.2⟩, hx'⟩) (not_le.mpr hx.2)
  have hat : a < t := by
    refine htab.1.lt_of_ne ?_
    rintro rfl
    refine htout ?_
    rw [hca]
    exact ⟨mem_chart_source E p, by simpa using hs0⟩
  -- the closed ball is closed in `M`, so the curve is in it at the time `t`
  have hclosed : IsClosed (closedBall (E := E) p s) :=
    (isCompact_closedBall ((Metric.closedBall_subset_closedBall hsr).trans hr)).isClosed
  have hct : c t ∈ closedBall (E := E) p s := by
    have h₁ : ContinuousWithinAt c (Ico a t) t :=
      (hc.continuousOn t htab).mono fun x hx => ⟨hx.1, hx.2.le.trans htab.2⟩
    have h₂ : t ∈ closure (Ico a t) := by
      rw [closure_Ico hat.ne]
      exact ⟨hat.le, le_rfl⟩
    have h₃ := h₁.mem_closure h₂ (fun x hx => hin x hx)
    have h₄ : ball (E := E) p s ⊆ closedBall (E := E) p s :=
      fun q hq => ⟨hq.1, Metric.ball_subset_closedBall hq.2⟩
    exact hclosed.closure_subset_iff.mpr h₄ h₃
  have hnorm : ‖chartAt E p (c t) - chartAt E p p‖ = s := by
    refine le_antisymm ?_ (not_lt.mp fun h => htout ⟨hct.1, ?_⟩)
    · simpa [dist_eq_norm] using hct.2
    · simpa [dist_eq_norm] using h
  have hmaps : MapsTo c (Icc a t) (closedBall (E := E) p r) := by
    intro x hx
    have : c x ∈ closedBall (E := E) p s := by
      rcases hx.2.eq_or_lt with rfl | h
      · exact hct
      · exact ⟨(hin x ⟨hx.1, h⟩).1, Metric.ball_subset_closedBall (hin x ⟨hx.1, h⟩).2⟩
    exact ⟨this.1, Metric.closedBall_subset_closedBall hsr this.2⟩
  have h := lower_curve hl0 hl hc t htab hmaps
  rw [hca, ← ofReal_norm, hnorm, ← ENNReal.ofReal_mul hl0.le] at h
  exact h.trans (pathELength_mono le_rfl htab.2)

/-- The segment in the chart. -/
theorem upper [ProperSpace E] {p : M} {r L : ℝ}
    (hr : Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).target)
    (hL : ∀ q ∈ closedBall (E := E) p r, ∀ v : E, ‖vec p q v‖ ≤ L * ‖v‖)
    {q : M} (hq : q ∈ ball (E := E) p r) :
    dist E p q ≤ ENNReal.ofReal (L * ‖chartAt E p q - chartAt E p p‖) := by
  set x₀ := chartAt E p p with hx₀
  set w := chartAt E p q - x₀ with hw
  have hwr : ‖w‖ < r := by simpa [dist_eq_norm] using hq.2
  set σ : ℝ → E := fun t => x₀ + t • w with hσ
  set c : ℝ → M := (extChartAt 𝓘(ℝ, E) p).symm ∘ σ with hc
  have hσr : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Metric.closedBall x₀ r := by
    intro t ht
    rw [mem_closedBall_iff_norm, hσ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg w]
  have hσt : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    intro t ht
    simpa using hr (hσr t ht)
  have hσs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ σ (Icc 0 1) :=
    (contMDiff_iff_contDiff.mpr (by fun_prop)).contMDiffOn
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c (Icc 0 1) :=
    (contMDiffOn_extChartAt_symm p).comp hσs hσt
  have hcσ : ∀ t ∈ Icc (0 : ℝ) 1, extChartAt 𝓘(ℝ, E) p (c t) = σ t := fun t ht =>
    (extChartAt 𝓘(ℝ, E) p).right_inv (hσt t ht)
  have hcm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ closedBall (E := E) p r := by
    intro t ht
    refine ⟨by simpa [hc] using (extChartAt 𝓘(ℝ, E) p).map_target (hσt t ht), ?_⟩
    have := hcσ t ht
    rw [mem_preimage, show chartAt E p (c t) = σ t by simpa using this]
    exact hσr t ht
  have hc0 : c 0 = p := by simp [hc, hσ, hx₀]
  have hc1 : c 1 = q := by
    have : c 1 = (chartAt E p).symm (chartAt E p q) := by simp [hc, hσ, hw]
    rw [this, (chartAt E p).left_inv hq.1]
  have hcurve : IsCurve E c 0 1 := .step .start zero_le_one hcs
  have := dist_le hcurve
  rw [hc0, hc1] at this
  refine this.trans ?_
  rw [length, pathELength_eq_lintegral_mfderivWithin_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc 0 1) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (L * ‖w‖) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hd : derivWithin (extChartAt 𝓘(ℝ, E) p ∘ c) (Icc 0 1) t = w := by
          rw [derivWithin_congr (f₁ := extChartAt 𝓘(ℝ, E) p ∘ c) (f := σ) hcσ (hcσ t ht)]
          have : HasDerivAt σ w t := by
            have h := ((hasDerivAt_id t).smul_const w).const_add x₀
            rw [one_smul] at h
            exact h
          exact this.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        rw [mfderivWithin_eq_vec zero_lt_one hcs ht (hcm t ht).1, hd, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hL _ (hcm t ht) _)
    _ = ENNReal.ofReal (L * ‖w‖) := by simp

/-- Step 2. -/
theorem step2 [ProperSpace E] [T2Space M] {p : M} {r : ℝ} (hr0 : 0 < r)
    (hr : Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).target) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧
      (∀ q ∈ ball (E := E) p r,
        ENNReal.ofReal (l * ‖chartAt E p q - chartAt E p p‖) ≤ dist E p q ∧
        dist E p q ≤ ENNReal.ofReal (L * ‖chartAt E p q - chartAt E p p‖)) ∧
      ∀ q ∉ ball (E := E) p r, ENNReal.ofReal (l * r) ≤ dist E p q := by
  obtain ⟨l, L, hl0, hlL, h⟩ := step1 (E := E) (p := p) hr
  have hl := fun q hq v => (h q hq v).1
  refine ⟨l, L, hl0, hlL, fun q hq => ⟨?_, ?_⟩, ?_⟩
  · refine le_dist fun c a b hc ha hb => ?_
    by_cases hstay : ∃ t ∈ Icc a b, c t ∉ ball (E := E) p r
    · refine le_trans ?_ (lower_leaving hl0 hr hl hr0 le_rfl hc ha hstay)
      have : ‖chartAt E p q - chartAt E p p‖ < r := by simpa [dist_eq_norm] using hq.2
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    · push Not at hstay
      have := lower_curve hl0 hl hc b ⟨hc.le, le_rfl⟩
        fun t ht => ⟨(hstay t ht).1, Metric.ball_subset_closedBall (hstay t ht).2⟩
      rwa [ha, hb, ← ofReal_norm, ← ENNReal.ofReal_mul hl0.le] at this
  · exact upper hr (fun q hq v => (h q hq v).2) hq
  · intro q hq
    refine le_dist fun c a b hc ha hb => ?_
    exact lower_leaving hl0 hr hl hr0 le_rfl hc ha ⟨b, ⟨hc.le, le_rfl⟩, by rwa [hb]⟩

/-! ### Step 3: a metric -/

theorem dist_self (p : M) : dist E p p = 0 := by
  have := dist_le (E := E) (c := fun _ => p) (a := 0) .start
  simpa [length] using this

/-- A curve that is run through later has the same length. -/
theorem length_shift {c : ℝ → M} {a b : ℝ} (h : IsCurve E c a b) (s : ℝ) :
    length (E := E) (fun t => c (t - s)) (a + s) (b + s) = length (E := E) c a b := by
  induction h with
  | start => simp [length]
  | @step b d h hbd hs ih =>
    rw [length, length, ← pathELength_add (b := b + s) (by linarith [h.le]) (by linarith),
      ← pathELength_add h.le hbd]
    refine congrArg₂ _ ih ?_
    have := pathELength_comp_of_monotoneOn (I := 𝓘(ℝ, E)) (γ := c) (a := b + s) (b := d + s)
      (f := fun t => t - s) (by linarith) (fun x _ y _ h => sub_le_sub_right h s)
      (by fun_prop) (by simpa using hs.mdifferentiableOn (by simp))
    simpa [Function.comp_def] using this

/-- A curve that is run through backwards has the same length. -/
theorem length_reverse {c : ℝ → M} {a b : ℝ} (h : IsCurve E c a b) :
    length (E := E) (fun t => c (-t)) (-b) (-a) = length (E := E) c a b := by
  induction h with
  | start => simp [length]
  | @step b d h hbd hs ih =>
    rw [length, length, ← pathELength_add (b := -b) (by linarith) (by linarith [h.le]),
      ← pathELength_add h.le hbd, add_comm]
    refine congrArg₂ _ ih ?_
    have := pathELength_comp_of_antitoneOn (I := 𝓘(ℝ, E)) (γ := c) (a := -d) (b := -b)
      (f := fun t => -t) (by linarith) (fun x _ y _ h => neg_le_neg h)
      (by fun_prop) (by simpa using hs.mdifferentiableOn (by simp))
    simpa [Function.comp_def] using this

theorem dist_comm_le (p q : M) : dist E q p ≤ dist E p q := by
  refine le_dist fun c a b hc ha hb => ?_
  have h := dist_le hc.reverse
  rwa [length_reverse hc, neg_neg, neg_neg, ha, hb] at h

/-- A curve from `p` to `q` followed by one from `q` to `m` is a curve from `p` to `m`. -/
theorem dist_triangle (p q m : M) : dist E p m ≤ dist E p q + dist E q m := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨u, hu, v, hv, huv⟩ := ENNReal.exists_add_lt_of_add_lt hr
  obtain ⟨c₁, a, b, h₁, ha, hb, hl₁⟩ := exists_curve hu
  obtain ⟨c₂, a', b', h₂, ha', hb', hl₂⟩ := exists_curve hv
  set c₃ : ℝ → M := fun t => c₂ (t - (b - a')) with hc₃
  have h₃ : IsCurve E c₃ b (b' + (b - a')) := by simpa using h₂.shift (b - a')
  have hl₃ : length (E := E) c₃ b (b' + (b - a')) < v := by
    have := length_shift h₂ (b - a')
    rw [add_sub_cancel] at this
    rwa [hc₃, this]
  set c : ℝ → M := fun t => if t ≤ b then c₁ t else c₃ t with hc
  have e₁ : EqOn c c₁ (Icc a b) := fun t ht => ite_eq_left ht.2
  have e₃ : EqOn c c₃ (Icc b (b' + (b - a'))) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [hc, hc₃, hb, ha']
    · exact ite_eq_right (not_le.mpr hlt)
  have hcc := (h₁.congr e₁).trans (h₃.congr e₃)
  have := dist_le hcc
  rw [e₁ ⟨le_rfl, h₁.le⟩, e₃ ⟨h₃.le, le_rfl⟩, ha, hc₃] at this
  simp only [add_sub_cancel_right, hb'] at this
  refine this.trans_lt (lt_trans ?_ huv)
  rw [length, ← pathELength_add h₁.le h₃.le, pathELength_congr e₁, pathELength_congr e₃]
  exact ENNReal.add_lt_add hl₁ hl₃

/-- The distances are finite, because `M` is connected. -/
theorem dist_lt_top [ProperSpace E] [T2Space M] [ConnectedSpace M] (p q : M) :
    dist E p q < ⊤ := by
  refine PreconnectedSpace.induction₂' (fun p q : M => dist E p q < ⊤) (fun p => ?_)
    ⟨fun p q m (h : dist E p q < ⊤) (h' : dist E q m < ⊤) =>
      (dist_triangle (E := E) p q m).trans_lt (ENNReal.add_lt_top.mpr ⟨h, h'⟩)⟩ p q
  obtain ⟨r, hr0, hr⟩ := exists_ball (E := E) p
  obtain ⟨l, L, -, -, h, -⟩ := step2 hr0 hr
  filter_upwards [ball_mem_nhds (E := E) hr0] with q hq
  have h₁ : dist E p q < ⊤ := (h q hq).2.trans_lt ENNReal.ofReal_lt_top
  exact ⟨h₁, (dist_comm_le (E := E) p q).trans_lt h₁⟩

/-- Different points have a positive distance. -/
theorem dist_pos [ProperSpace E] [T2Space M] {p q : M} (hpq : q ≠ p) : 0 < dist E p q := by
  obtain ⟨r, hr0, hr⟩ := exists_ball (E := E) p
  obtain ⟨l, L, hl0, -, h, h'⟩ := step2 hr0 hr
  by_cases hq : q ∈ ball (E := E) p r
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hl0 ?_)) (h q hq).1
    rw [norm_pos_iff, sub_ne_zero]
    exact fun e => hpq ((chartAt E p).injOn hq.1 (mem_chart_source E p) e)
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hl0 hr0)) (h' q hq)

/-- Certifies `geo.riemannian.distance.proof`. On a connected Riemannian manifold the infimum
`dist E` of the lengths of piecewise smooth curves is finite and (a) a metric, and (b) its open
sets are the open sets of the manifold. -/
theorem distance [FiniteDimensional ℝ E] [T2Space M] [ConnectedSpace M] :
    ((∀ p q : M, dist E p q < ⊤) ∧ (∀ p q : M, dist E p q = 0 ↔ p = q) ∧
      (∀ p q : M, dist E p q = dist E q p) ∧
      ∀ p q m : M, dist E p m ≤ dist E p q + dist E q m) ∧
    ∀ U : Set M, IsOpen U ↔
      ∀ p ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ q, dist E p q < ENNReal.ofReal ε → q ∈ U := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine ⟨⟨dist_lt_top, fun p q => ⟨fun h => ?_, ?_⟩,
    fun p q => le_antisymm (dist_comm_le q p) (dist_comm_le p q), dist_triangle⟩, fun U => ?_⟩
  · by_contra hne
    exact (dist_pos (E := E) (Ne.symm hne)).ne' h
  · rintro rfl
    exact dist_self p
  -- Step 4
  rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun p _ => ?_
  obtain ⟨r, hr0, hr⟩ := exists_ball (E := E) p
  obtain ⟨l, L, hl0, hlL, h, h'⟩ := step2 hr0 hr
  constructor
  · -- a set `|x| < s` lies in `U`, and it contains a ball of the metric
    intro hU
    obtain ⟨s, hs0, hsr, hsU⟩ := exists_ball_subset (E := E) hr0 hU
    refine ⟨l * s, mul_pos hl0 hs0, fun q hq => hsU ?_⟩
    have hqr : q ∈ ball (E := E) p r := by
      by_contra hqr
      have := (h' q hqr).trans_lt (hq.trans_le (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hsr hl0.le)))
      exact lt_irrefl _ this
    have := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hl0 hs0)).mp ((h q hqr).1.trans_lt hq)
    refine ⟨hqr.1, ?_⟩
    simpa [dist_eq_norm] using lt_of_mul_lt_mul_left this hl0.le
  · -- a ball of the metric contains a set `|x| < s`
    rintro ⟨ε, hε, hU⟩
    have hL0 : 0 < L := hl0.trans_le hlL
    refine mem_of_superset (ball_mem_nhds (E := E) (lt_min hr0 (div_pos hε hL0))) fun q hq => ?_
    have hq' : ‖chartAt E p q - chartAt E p p‖ < min r (ε / L) :=
      mem_ball_iff_norm.mp hq.2
    refine hU q (((h q ⟨hq.1, ?_⟩).2).trans_lt ?_)
    · simpa [dist_eq_norm] using hq'.trans_le (min_le_left _ _)
    · refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
      have := hq'.trans_le (min_le_right _ _)
      rwa [lt_div_iff₀ hL0, mul_comm] at this

end Arche.Lessons.Riemannian.Distance
