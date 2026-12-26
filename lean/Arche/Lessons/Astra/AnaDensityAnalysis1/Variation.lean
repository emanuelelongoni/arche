import Arche.Lessons.LebesgueMeasure.Monotone

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Astra.AnaDensityAnalysis1.Variation

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {a b : ℝ} {f : ℝ → ℝ}

/-- The two increasing functions bound every division sum by their total increments. -/
private theorem difference_bound (ab : a ≤ b) {g h : ℝ → ℝ}
    (mg : MonotoneOn g (Icc a b)) (mh : MonotoneOn h (Icc a b))
    (eq : EqOn f (g - h) (Icc a b)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (g b - g a + (h b - h a)) := by
  apply iSup_le
  rintro ⟨n, u, hu, us⟩
  let k := fun x => g x + h x
  have mk : MonotoneOn k (Icc a b) := mg.add mh
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (k (u (i+1)) - k (u i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change edist (f (u (i+1))) (f (u i)) ≤ _
      rw [edist_dist, Real.dist_eq, eq (us _), eq (us _)]
      apply ENNReal.ofReal_le_ofReal
      simp only [Pi.sub_apply, k, abs_le]
      constructor <;> linarith [mg (us i) (us (i+1)) (hu i.le_succ), mh (us i) (us (i+1)) (hu i.le_succ)]
    _ = ENNReal.ofReal (k (u n) - k (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        sub_nonneg.mpr (mk (us i) (us (i+1)) (hu i.le_succ))), Finset.sum_range_sub (fun i => k (u i))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have l := mk (left_mem_Icc.mpr ab) (us 0) (us 0).1
      have r := mk (us n) (right_mem_Icc.mpr ab) (us n).2
      unfold k at *
      linarith

/-- On a subinterval the increment of V equals the entire variation on that interval. -/
private theorem increment (ab : a ≤ b) (hf : BoundedVariationOn f (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (xy : x ≤ y) :
    variationOnFromTo f (Icc a b) a y - variationOnFromTo f (Icc a b) a x =
      (eVariationOn f (Icc x y)).toReal := by
  rw [variationOnFromTo.sub_right hf.locallyBoundedVariationOn (left_mem_Icc.mpr ab) hy hx,
    variationOnFromTo.eq_of_le _ _ xy, inter_eq_self_of_subset_right (Icc_subset_Icc hx.1 hy.2)]

/-- Use a division missing the endpoint at which continuity is tested. Continuity of f
allows the endpoint to be moved arbitrarily little without losing any of the supremum.
The rest of the division then bounds the possible change of V next to that endpoint. -/
private theorem continuous_variation (ab : a ≤ b) (hf : BoundedVariationOn f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) : ContinuousOn (variationOnFromTo f (Icc a b) a) (Icc a b) := by
  let V := variationOnFromTo f (Icc a b) a
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  have m : MonotoneOn V (Icc a b) :=
    variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn ha
  intro x hx
  change Tendsto V (𝓝[Icc a b] x) (𝓝 (V x))
  apply tendsto_order.mpr
  constructor
  · intro c h
    by_cases ca : c < V a
    · filter_upwards [self_mem_nhdsWithin] with y hy using ca.trans_le (m ha hy hy.1)
    have ax : a < x := hx.1.lt_of_ne (by rintro rfl; exact ca h)
    have cl : ContinuousWithinAt f (Iic x) x := (hc x hx).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ax))
        self_mem_nhdsWithin) (fun y hy => ⟨hy.1, le_trans hy.2 hx.2⟩))
    have big : ENNReal.ofReal (c - V a) < eVariationOn f (Ico a x) := by
      rw [eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt cl,
        ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr (not_lt.mp ca))
          (hf.mono (Icc_subset_Icc le_rfl hx.2)), ← increment ab hf ha hx ax.le]
      exact sub_lt_sub_right h _
    obtain ⟨u, _, v, hv, _, k⟩ := eVariationOn.exists_lt_eVariationOn_inter_Icc big
    have vi : v ∈ Icc a b := ⟨hv.1, hv.2.le.trans hx.2⟩
    have cv : c < V v := by
      have t := k.trans_le (eVariationOn.mono f (show Ico a x ∩ Icc u v ⊆ Icc a v from
        fun _ hy => ⟨hy.1.1, hy.2.2⟩))
      rw [ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr (not_lt.mp ca))
          (hf.mono (Icc_subset_Icc le_rfl vi.2)), ← increment ab hf ha vi vi.1] at t
      exact (sub_lt_sub_iff_right _).mp t
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hv.2)]
      with y hy vy using cv.trans_le (m vi hy vy)
  · intro c h
    by_cases bc : V b < c
    · filter_upwards [self_mem_nhdsWithin] with y hy using (m hy hb hy.2).trans_lt bc
    have xb : x < b := hx.2.lt_of_ne (by rintro rfl; exact bc h)
    have cr : ContinuousWithinAt f (Ici x) x := (hc x hx).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds xb))) (fun y hy => ⟨le_trans hx.1 hy.1, hy.2⟩))
    have big : ENNReal.ofReal (V b - c) < eVariationOn f (Ioc x b) := by
      rw [eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt cr,
        ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr (not_lt.mp bc))
          (hf.mono (Icc_subset_Icc hx.1 le_rfl)), ← increment ab hf hx hb xb.le]
      exact sub_lt_sub_left h _
    obtain ⟨u, hu, v, _, _, k⟩ := eVariationOn.exists_lt_eVariationOn_inter_Icc big
    have ui : u ∈ Icc a b := ⟨hx.1.trans hu.1.le, hu.2⟩
    have uc : V u < c := by
      have t := k.trans_le (eVariationOn.mono f (show Ioc x b ∩ Icc u v ⊆ Icc u b from
        fun _ hy => ⟨hy.2.1, hy.1.2⟩))
      rw [ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr (not_lt.mp bc))
          (hf.mono (Icc_subset_Icc ui.1 le_rfl)), ← increment ab hf ui hb ui.2] at t
      exact (sub_lt_sub_iff_left _).mp t
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hu.1)]
      with y hy yu using (m hy ui yu).trans_lt uc

/-- For a function on [a,b], finite total variation is equivalent to being a difference
of increasing functions. For continuous functions the two summands can be continuous,
and the integral of the absolute derivative is bounded by the total variation. -/
theorem variation (ab : a ≤ b) (f : ℝ → ℝ) :
    (eVariationOn f (Icc a b) < ∞ ↔ ∃ g h : ℝ → ℝ, MonotoneOn g (Icc a b) ∧
      MonotoneOn h (Icc a b) ∧ EqOn f (g - h) (Icc a b)) ∧
    (ContinuousOn f (Icc a b) → eVariationOn f (Icc a b) < ∞ →
      (∃ g h : ℝ → ℝ, MonotoneOn g (Icc a b) ∧ MonotoneOn h (Icc a b) ∧
        ContinuousOn g (Icc a b) ∧ ContinuousOn h (Icc a b) ∧ EqOn f (g - h) (Icc a b)) ∧
      (∀ᵐ x ∂volume.restrict (Ioo a b), ∃ d, HasDerivAt f d x) ∧
      IntervalIntegrable (fun x => |deriv f x|) volume a b ∧
      (∫ x in a..b, |deriv f x|) ≤ (eVariationOn f (Icc a b)).toReal) := by
  let V := variationOnFromTo f (Icc a b) a
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  have eq : V - (V - f) = f := sub_sub_cancel _ _
  have split (hf : BoundedVariationOn f (Icc a b)) :
      MonotoneOn V (Icc a b) ∧ MonotoneOn (V - f) (Icc a b) ∧ MonotoneOn (V + f) (Icc a b) := by
    refine ⟨variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn ha, ?_, ?_⟩
    all_goals
      intro x hx y hy xy
      have l : |f y - f x| ≤ V y - V x :=
        variationOnFromTo.abs_sub_le_sub_of_le hf.locallyBoundedVariationOn ha hx hy xy
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith [(abs_le.mp l).1, (abs_le.mp l).2]
  constructor
  · constructor
    · intro hf
      obtain ⟨m, n, _⟩ := split hf.ne
      exact ⟨V, V - f, m, n, fun _ _ => congrFun eq.symm _⟩
    · rintro ⟨g, h, mg, mh, e⟩
      exact (difference_bound ab mg mh e).trans_lt ENNReal.ofReal_lt_top
  intro hc hf
  obtain ⟨m, n, p⟩ := split hf.ne
  have vc : ContinuousOn V (Icc a b) := continuous_variation ab hf.ne hc
  refine ⟨⟨V, V - f, m, n, vc, vc.sub hc, fun _ _ => congrFun eq.symm _⟩, ?_⟩
  obtain ⟨dv, iv, bound⟩ := Arche.Lessons.LebesgueMeasure.Monotone.monotone ab vc m
  have dw := (Arche.Lessons.LebesgueMeasure.Monotone.monotone ab (vc.sub hc) n).1
  have df : ∀ᵐ x ∂volume.restrict (Ioo a b), ∃ d, HasDerivAt f d x := by
    filter_upwards [dv, dw] with x ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨v - w, eq ▸ hv.sub hw⟩
  have dom : ∀ᵐ x ∂volume.restrict (Ioo a b), |deriv f x| ≤ deriv V x := by
    filter_upwards [dv, df, ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with x ⟨v, hv⟩ ⟨d, hd⟩ hx
    have nonneg {g : ℝ → ℝ} (mg : MonotoneOn g (Icc a b)) : 0 ≤ deriv g x := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact mg.derivWithin_nonneg
    have l := nonneg p
    have r := nonneg n
    rw [(hv.add hd).deriv] at l
    rw [(hv.sub hd).deriv] at r
    rw [hv.deriv, hd.deriv, abs_le]
    constructor <;> linarith
  have ig := (intervalIntegrable_iff_integrableOn_Ioo_of_le ab).mp iv
  have i : IntegrableOn (fun x => |deriv f x|) (Ioo a b) volume := by
    refine Integrable.mono' ig (measurable_deriv f).abs.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_abs] using dom
  refine ⟨df, (intervalIntegrable_iff_integrableOn_Ioo_of_le ab).mpr i,
    le_trans ?_ (bound.trans_eq (increment ab hf.ne ha hb ab))⟩
  rw [intervalIntegral.integral_of_le ab, intervalIntegral.integral_of_le ab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact integral_mono_ae i ig dom

end Arche.Lessons.Astra.AnaDensityAnalysis1.Variation
