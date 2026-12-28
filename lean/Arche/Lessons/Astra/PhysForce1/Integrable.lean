import Mathlib

open Set MeasureTheory
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Integrable

/-- On either half of the interval the distance d to the corresponding wall
times the positive secant slope w is precisely the energy difference.
The minimum κ of w gives a uniform linear lower bound there. -/
private lemma compare {l r m E : ℝ} {d w V : ℝ → ℝ} (lr : l ≤ r) (hm : 0 < m)
    (hc : ContinuousOn V (Icc l r)) (hw : ContinuousOn w (Icc l r))
    (pos : ∀ t ∈ Icc l r, 0 < w t) (hd : ∀ t ∈ Ioo l r, 0 < d t)
    (he : ∀ t, E - V t = w t * d t)
    (hi : IntervalIntegrable (fun t => d t ^ (-(1/2) : ℝ)) volume l r) :
    IntervalIntegrable (fun s => √(m/(2*(E-V s)))) volume l r := by
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr) hw
  let κ := w z
  have hk : 0 < κ := pos z hz
  have low (s) (hs : s ∈ Ioo l r) : κ * d s ≤ E - V s := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (hzmin (Ioo_subset_Icc_self hs)) (hd s hs).le
  have hp (s) (hs : s ∈ Ioo l r) := lt_of_lt_of_le (mul_pos hk (hd s hs)) (low s hs)
  have hc' : ContinuousOn (fun s => √(m/(2*(E-V s)))) (Ioo l r) := by
    apply ContinuousOn.sqrt
    exact continuousOn_const.div (continuousOn_const.mul
      (continuousOn_const.sub (hc.mono Ioo_subset_Icc_self))) (fun s hs =>
        (mul_pos (by norm_num : (0:ℝ) < 2) (hp s hs)).ne')
  have bound := hi.const_mul (Real.sqrt (m / (2*κ)))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le lr] at bound ⊢
  apply bound.integrable.mono' (hc'.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have ds := hd s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_neg ds.le,
    ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity), ← div_mul_eq_div_div]
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (mul_pos (by norm_num) (hp s hs)) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (low s hs) hm.le]

theorem integrable {J : Set ℝ} {a b E m : ℝ} {V : ℝ → ℝ}
    (op : IsOpen J) (co : Convex ℝ J) (ca : a ∈ J) (cb : b ∈ J)
    (lt : a < b) (smooth : ContDiffOn ℝ 2 V J) (hm : 0 < m)
    (left : V a = E) (right : V b = E) (low : ∀ s ∈ Ioo a b, V s < E)
    (da : deriv V a < 0) (db : 0 < deriv V b) :
    IntervalIntegrable (fun s => √(m/(2*(E-V s)))) volume a b := by
  let c := (a+b)/2
  have ac : a < c := by unfold c; linarith
  have cb' : c < b := by unfold c; linarith
  have cc := co.ordConnected.out ca cb (show c ∈ Icc a b from ⟨ac.le,cb'.le⟩)
  have sc (x) (hx : x ∈ J) : ContinuousOn (dslope V x) J :=
    (continuousOn_dslope (op.mem_nhds hx)).mpr
      ⟨smooth.continuousOn, (smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by norm_num)⟩
  have power (x y : ℝ) : IntervalIntegrable (fun s => s ^ (-(1/2) : ℝ)) volume x y :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply IntervalIntegrable.trans (b := c)
  · have sub := co.ordConnected.out ca cc
    apply compare (d := fun s => s-a) (w := fun s => -dslope V a s)
      ac.le hm (smooth.continuousOn.mono sub) ((sc a ca).mono sub).neg
    · intro s hs
      rcases hs.1.eq_or_lt with rfl | h
      · simpa [dslope_same] using da
      rw [dslope_of_ne _ h.ne', slope_def_field, left]
      exact neg_pos.mpr (div_neg_of_neg_of_pos
        (sub_neg.mpr (low s ⟨h,hs.2.trans_lt cb'⟩)) (sub_pos.mpr h))
    · exact fun _ hs => sub_pos.mpr hs.1
    · intro s
      have e := sub_smul_dslope V a s
      rw [smul_eq_mul, left] at e
      linarith
    · simpa using (power 0 (c-a)).comp_sub_right a
  · have sub := co.ordConnected.out cc cb
    apply compare (d := fun s => b-s) (w := dslope V b)
      cb'.le hm (smooth.continuousOn.mono sub) ((sc b cb).mono sub)
    · intro s hs
      rcases hs.2.eq_or_lt with rfl | h
      · simpa [dslope_same] using db
      rw [dslope_of_ne _ h.ne, slope_def_field, right]
      exact div_pos_of_neg_of_neg (sub_neg.mpr (low s ⟨ac.trans_le hs.1,h⟩)) (sub_neg.mpr h)
    · exact fun _ hs => sub_pos.mpr hs.2
    · intro s
      have e := sub_smul_dslope V b s
      rw [smul_eq_mul, right] at e
      linarith
    · simpa using (power (b-c) 0).comp_sub_left b

end Arche.Lessons.Astra.PhysForce1.Integrable
