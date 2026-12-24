import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Derivatives.Darboux
variable {a b c : ℝ} {f d : ℝ → ℝ}

private lemma rising (ab : a < b) (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (ha : d a < c) (hb : c < d b) : c ∈ d '' Icc a b := by
  let g := fun t => f t - c*t
  have dg (t) (ht : t ∈ Icc a b) : HasDerivWithinAt g (d t - c) (Icc a b) t := by
    simpa [g] using! (h t ht).sub ((hasDerivWithinAt_id t _).const_mul c)
  obtain ⟨x,hx,hm⟩ : ∃ x ∈ Icc a b, IsMinOn g (Icc a b) x :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le)
      (fun t ht => (dg t ht).continuousWithinAt)
  have ax : a < x := by
    by_contra! he
    have eq := le_antisymm he hx.1
    have lim : Tendsto (slope g a) (𝓝[>] a) (𝓝 (d a - c)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (dg a (left_mem_Icc.mpr ab.le))).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ab)]
            with y hy hby using ⟨⟨le_of_lt hy,le_of_lt hby⟩,ne_of_gt hy⟩)))
    obtain ⟨y,hy,hya,hyb⟩ := ((lim.eventually (eventually_lt_nhds (sub_neg.mpr ha))).and
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ab))))).exists
    rw [slope_def_field] at hy
    rw [eq] at hm
    exact hy.not_ge (div_nonneg (sub_nonneg.mpr (hm ⟨le_of_lt hya,le_of_lt hyb⟩))
      (sub_nonneg.mpr (le_of_lt hya)))
  have xb : x < b := by
    by_contra! he
    have eq := le_antisymm hx.2 he
    have lim : Tendsto (slope g b) (𝓝[<] b) (𝓝 (d b - c)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp (dg b (right_mem_Icc.mpr ab.le))).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ab)]
            with y hy hay using ⟨⟨le_of_lt hay,le_of_lt hy⟩,ne_of_lt hy⟩)))
    obtain ⟨y,hy,hyb,hya⟩ := ((lim.eventually (eventually_gt_nhds (sub_pos.mpr hb))).and
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ab))))).exists
    rw [slope_def_field] at hy
    rw [eq] at hm
    exact hy.not_ge (div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hm ⟨le_of_lt hya,le_of_lt hyb⟩)) (sub_nonpos.mpr (le_of_lt hyb)))
  have N := Icc_mem_nhds ax xb
  exact ⟨x,hx,sub_eq_zero.mp ((hm.isLocalMin N).hasDerivAt_eq_zero ((dg x hx).hasDerivAt N))⟩

/-- ana.deriv.darboux.proof-by-an-extreme-value -/
theorem minimum (ab : a < b) (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hc : c ∈ uIcc (d a) (d b)) : c ∈ d '' Icc a b := by
  by_cases ha : d a = c
  · exact ⟨a,left_mem_Icc.mpr ab.le,ha⟩
  by_cases hb : d b = c
  · exact ⟨b,right_mem_Icc.mpr ab.le,hb⟩
  rcases mem_uIcc.mp hc with H | H
  · exact rising ab h (H.1.lt_of_ne ha) (H.2.lt_of_ne (Ne.symm hb))
  obtain ⟨x,hx,he⟩ := rising (f := -f) (d := -d) (c := -c) ab
    (fun t ht => (h t ht).neg) (neg_lt_neg (H.2.lt_of_ne (Ne.symm ha)))
    (neg_lt_neg (H.1.lt_of_ne hb))
  exact ⟨x,hx,neg_injective he⟩

/-- ana.deriv.darboux.proof-by-chords -/
theorem chords (ab : a < b) (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hc : c ∈ uIcc (d a) (d b)) : c ∈ d '' Icc a b := by
  let p := fun t => Function.update (slope f t) t (d t)
  have cont (t) (ht : t ∈ Icc a b) : ContinuousOn (p t) (uIcc a b) := by
    rw [uIcc_of_le ab.le]
    intro x hx
    by_cases e : x = t
    · subst x
      exact continuousWithinAt_update_same.mpr (hasDerivWithinAt_iff_tendsto_slope.mp (h t ht))
    apply (continuousWithinAt_update_of_ne e).mpr
    rw [show slope f t = fun y => (f y - f t) / (y - t) from funext (slope_def_field f t)]
    exact ((h x hx).continuousWithinAt.sub continuousWithinAt_const).div
      (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr e)
  have mid : p a b = p b a := by simp [p,ab.ne,ab.ne',slope_comm f a b]
  have alt : c ∈ uIcc (p a a) (p a b) ∪ uIcc (p b a) (p b b) := by
    rw [mid]
    apply uIcc_subset_uIcc_union_uIcc
    simpa [p] using hc
  have chord {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (uv : u < v)
      (e : slope f u v = c) : c ∈ d '' Icc a b := by
    have sub := Icc_subset_Icc hu.1 hv.2
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d uv
      (fun t ht => (h t (sub ht)).continuousWithinAt.mono sub)
      (fun t ht => (h t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (hu.1.trans_lt ht.1) (ht.2.trans_le hv.2)))
    exact ⟨x,sub (Ioo_subset_Icc_self hx),he.trans ((slope_def_field f u v).symm.trans e)⟩
  rcases alt with H | H
  · obtain ⟨x,hx,he⟩ := intermediate_value_uIcc (cont a (left_mem_Icc.mpr ab.le)) H
    rw [uIcc_of_le ab.le] at hx
    rcases hx.1.eq_or_lt with rfl | lt
    · exact ⟨a,hx,by simpa [p] using he⟩
    exact chord (left_mem_Icc.mpr ab.le) hx lt (by simpa [p,lt.ne'] using he)
  obtain ⟨x,hx,he⟩ := intermediate_value_uIcc (cont b (right_mem_Icc.mpr ab.le)) H
  rw [uIcc_of_le ab.le] at hx
  rcases hx.2.eq_or_lt with rfl | lt
  · exact ⟨x,hx,by simpa [p] using he⟩
  exact chord hx (right_mem_Icc.mpr ab.le) lt (by rw [slope_comm]; simpa [p,lt.ne] using he)

