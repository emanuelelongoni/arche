import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Return

open Set Filter Topology
noncomputable section

/-- A nonnegative maximum reached after the left endpoint would have
nonnegative left derivative, contradicting the equation. -/
lemma no_rise {v a : ℝ → ℝ} {u w : ℝ} (huw : u < w)
    (hc : ContinuousOn v (Icc u w))
    (hd : ∀ t ∈ Ioc u w, 0 ≤ v t → HasDerivAt v (a t) t ∧ a t < 0)
    (hu : v u ≤ 0) : v w < 0 := by
  by_contra! hw
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huw.le) hc
  obtain ⟨c,hc',hmax'⟩ : ∃ c ∈ Ioc u w, IsMaxOn v (Icc u w) c := by
    rcases hb.1.eq_or_lt with h|h
    · subst b
      exact ⟨w, ⟨huw,le_rfl⟩, fun _ ht => (hmax ht).trans (hu.trans hw)⟩
    · exact ⟨b,⟨h,hb.2⟩,hmax⟩
  have hvc : 0 ≤ v c := hw.trans (hmax' (right_mem_Icc.mpr huw.le))
  obtain ⟨hcder,hneg⟩ := hd c hc' hvc
  refine (not_le_of_gt hneg) (ge_of_tendsto
    (hcder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE c)) ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hc'.1)] with t ht ht'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax' ⟨le_of_lt ht', le_trans
    (le_of_lt ht) hc'.2⟩)) (sub_nonpos.mpr (le_of_lt ht))

lemma rise {f : ℝ → ℝ} {u w : ℝ} (huw : u < w)
    (hc : ContinuousOn f (Icc u w))
    (hd : ∀ t ∈ Ioo u w, ∃ d : ℝ, HasDerivAt f d t ∧ 0 < d) :
    f u < f w := by
  have hd' (t) (ht : t ∈ Ioo u w) : HasDerivAt f (deriv f t) t ∧ 0 < deriv f t := by
    obtain ⟨d,h,hp⟩ := hd t ht
    rw [h.deriv]
    exact ⟨h,hp⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) huw hc (fun t h => (hd' t h).1)
  have hp := (hd' t ht).2
  rw [he, lt_div_iff₀ (sub_pos.mpr huw)] at hp
  linarith

variable {m g T : ℝ} {x v a R : ℝ → ℝ}

lemma turn (hm : 0 < m) (hg : 0 < g) (hr : R 0 = 0)
    (hopp : ∀ z ≠ 0, R z * z < 0)
    (vc : ContinuousOn v (Icc 0 T))
    (vd : ∀ t ∈ Ioo 0 T, HasDerivAt v (a t) t)
    (eq : ∀ t ∈ Ioo 0 T, m * a t = -m*g + R (v t))
    {u w : ℝ} (hu : 0 ≤ u) (huw : u < w) (hw : w < T) (hvu : v u ≤ 0) : v w < 0 := by
  refine no_rise (a := a) huw (vc.mono (Icc_subset_Icc hu hw.le)) ?_ hvu
  intro t ht hv
  have ht' : t ∈ Ioo 0 T := ⟨hu.trans_lt ht.1,ht.2.trans_lt hw⟩
  refine ⟨vd t ht', ?_⟩
  have h : R (v t) ≤ 0 := by
    rcases hv.eq_or_lt with h|h
    · rw [← h,hr]
    · exact le_of_lt (neg_of_mul_neg_left (hopp _ h.ne') h.le)
  exact neg_of_mul_neg_right (by rw [eq t ht']; nlinarith : m * a t < 0) hm.le

/-- The negative of mechanical energy increases on either leg. -/
lemma energy (hopp : ∀ z ≠ 0, R z * z < 0)
    (vc : ContinuousOn v (Icc 0 T)) (xc : ContinuousOn x (Icc 0 T))
    (vd : ∀ t ∈ Ioo 0 T, HasDerivAt v (a t) t)
    (xd : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t)
    (eq : ∀ t ∈ Ioo 0 T, m * a t = -m*g + R (v t))
    {u w : ℝ} (hu : 0 ≤ u) (huw : u < w) (hw : w ≤ T)
    (hn : ∀ t ∈ Ioo u w, v t ≠ 0) :
    m/2 * (v w)^2 + m*g*x w < m/2 * (v u)^2 + m*g*x u := by
  apply neg_lt_neg_iff.mp
  apply rise (f := fun t => -(m/2 * (v t)^2 + m*g*x t)) huw
  · apply ContinuousOn.mono _ (Icc_subset_Icc hu hw)
    fun_prop
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨hu.trans_lt ht.1,ht.2.trans_le hw⟩
  refine ⟨_, ((((vd t ht').pow 2).const_mul (m/2)).add
    ((xd t ht').const_mul (m*g))).neg, ?_⟩
  norm_num
  nlinarith [hopp (v t) (hn t ht), congrArg (fun z => z * v t) (eq t ht')]

/-- Compare with the vacuum velocity measured from the instant of rest.
On the way up v + gt decreases, and on the way down it increases. -/
lemma comparison (hm : 0 < m) (hopp : ∀ z ≠ 0, R z * z < 0)
    (vc : ContinuousOn v (Icc 0 T))
    (vd : ∀ t ∈ Ioo 0 T, HasDerivAt v (a t) t)
    (eq : ∀ t ∈ Ioo 0 T, m * a t = -m*g + R (v t))
    {S : ℝ} (hs : S ∈ Ioo 0 T) (hz : v S = 0)
    (hu : ∀ t ∈ Ioo 0 S, 0 < v t) (hw : ∀ t ∈ Ioo S T, v t < 0)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (hne : t ≠ S) : 0 < v t + g * (t-S) := by
  have h (z) (hz' : z ∈ Ioo 0 T) : HasDerivAt (fun y => v y + g*y) (a z + g*1) z :=
    (vd z hz').add ((hasDerivAt_id' z).const_mul g)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have H : -(v t + g*t) < -(v S + g*S) := by
      apply rise (f := fun y => -(v y + g*y)) hlt
      · apply ContinuousOn.mono _ (Icc_subset_Icc ht.1.le hs.2.le)
        fun_prop
      intro z hz'
      have hi : z ∈ Ioo 0 S := ⟨ht.1.trans hz'.1,hz'.2⟩
      have hj : z ∈ Ioo 0 T := ⟨hi.1,hi.2.trans hs.2⟩
      have hr := neg_of_mul_neg_left (hopp _ (hu z hi).ne') (hu z hi).le
      refine ⟨_, (h z hj).neg, neg_pos.mpr ?_⟩
      exact neg_of_mul_neg_right (by nlinarith [eq z hj] : m * (a z + g*1) < 0) hm.le
    linarith
  · have H : v S + g*S < v t + g*t := by
      apply rise (f := fun y => v y + g*y) hlt
      · apply ContinuousOn.mono _ (Icc_subset_Icc hs.1.le ht.2.le)
        fun_prop
      intro z hz'
      have hi : z ∈ Ioo S T := ⟨hz'.1,hz'.2.trans ht.2⟩
      have hj : z ∈ Ioo 0 T := ⟨hs.1.trans hi.1,hi.2⟩
      have hr := pos_of_mul_neg_left (hopp _ (hw z hi).ne) (hw z hi).le
      refine ⟨_, h z hj, ?_⟩
      exact pos_of_mul_pos_right (by nlinarith [eq z hj] : 0 < m * (a z + g*1)) hm.le
    linarith

lemma duration (hg : 0 < g) (xc : ContinuousOn x (Icc 0 T))
    (xd : ∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t) (hx : x 0 = x T)
    {S : ℝ} (hs : S ∈ Ioo 0 T)
    (compare : ∀ t ∈ Ioo 0 T, t ≠ S → 0 < v t + g * (t-S)) :
    S < T-S := by
  let f := fun t => x t + g/2 * (t-S)^2
  have cf : ContinuousOn f (Icc 0 T) := by unfold f; fun_prop
  have df (t : ℝ) (ht : t ∈ Ioo 0 T) (hn : t ≠ S) : ∃ d : ℝ, HasDerivAt f d t ∧ 0 < d := by
    refine ⟨_, (xd t ht).add ((((hasDerivAt_id' t).sub_const S).pow 2).const_mul (g/2)), ?_⟩
    norm_num
    linarith [compare t ht hn]
  have h₁ := rise hs.1 (cf.mono (Icc_subset_Icc le_rfl hs.2.le))
    (fun z hz => df z ⟨hz.1,hz.2.trans hs.2⟩ hz.2.ne)
  have h₂ := rise hs.2 (cf.mono (Icc_subset_Icc hs.1.le le_rfl))
    (fun z hz => df z ⟨hs.1.trans hz.1,hz.2⟩ hz.1.ne')
  have hh := h₁.trans h₂
  unfold f at hh
  rw [hx,add_lt_add_iff_left,zero_sub,neg_sq] at hh
  have hh' := lt_of_mul_lt_mul_left hh (by positivity)
  nlinarith [hs.1,hs.2]

/-- The dissipative sign alone suffices. Neither regularity of R nor the
absence of earlier returns is needed. Derivatives at endpoints are one-sided. -/
theorem certificate (hm : 0 < m) (hg : 0 < g) (ht : 0 < T)
    (hr : R 0 = 0) (hopp : ∀ z ≠ 0, R z * z < 0)
    (hv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v (a t) (Icc 0 T) t)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (eq : ∀ t ∈ Ioo 0 T, m * a t = -m*g + R (v t))
    (h0 : x 0 = 0) (hT : x T = 0) (hp : 0 < v 0) :
    |v T| < v 0 ∧ ∃ S ∈ Ioo 0 T, v S = 0 ∧
      (∀ t ∈ Ioo 0 T, v t = 0 → t = S) ∧ S < T-S ∧
      (∀ u ∈ Ico 0 S, ∀ w ∈ Ioc S T, x u = x w → |v w| < |v u|) := by
  have vc : ContinuousOn v (Icc 0 T) := fun t h => (hv t h).continuousWithinAt
  have xc : ContinuousOn x (Icc 0 T) := fun t h => (hx t h).continuousWithinAt
  have vd (t) (h : t ∈ Ioo 0 T) :=
    (hv t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  have xd (t) (h : t ∈ Ioo 0 T) :=
    (hx t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  have he := h0.trans hT.symm
  obtain ⟨S,hs,hz⟩ := exists_hasDerivAt_eq_zero ht xc he xd
  have hu (t) (h : t ∈ Ioo 0 S) : 0 < v t := by
    by_contra! hle
    exact (turn hm hg hr hopp vc vd eq h.1.le h.2 hs.2 hle).ne hz
  have hw (t) (h : t ∈ Ioo S T) : v t < 0 :=
    turn hm hg hr hopp vc vd eq hs.1.le h.1 h.2 hz.le
  have slower (u) (h : u ∈ Ico 0 S) (w) (h' : w ∈ Ioc S T) (heq : x u = x w) :
      |v w| < |v u| := by
    have e₁ := energy hopp vc xc vd xd eq h.1 h.2 hs.2.le
      (fun z hz' => (hu z ⟨h.1.trans_lt hz'.1,hz'.2⟩).ne')
    have e₂ := energy hopp vc xc vd xd eq hs.1.le h'.1 h'.2
      (fun z hz' => (hw z ⟨hz'.1,hz'.2.trans_le h'.2⟩).ne)
    have e := e₂.trans e₁
    rw [heq, add_lt_add_iff_right] at e
    exact sq_lt_sq.mp (lt_of_mul_lt_mul_left e (by positivity))
  refine ⟨by simpa [abs_of_pos hp] using slower 0 ⟨le_rfl,hs.1⟩ T ⟨hs.2,le_rfl⟩ he,
    S,hs,hz,?_,duration hg xc xd he hs (comparison hm hopp vc vd eq hs hz hu hw),slower⟩
  intro t h hvz
  rcases lt_trichotomy t S with hh|hh|hh
  · exact False.elim ((hu t ⟨h.1,hh⟩).ne' hvz)
  · exact hh
  · exact False.elim ((hw t ⟨hh,h.2⟩).ne hvz)

end
end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Return
