import Mathlib

open Filter Topology Set Real intervalIntegral
namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Distance

noncomputable def way (v : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, v x

private lemma offset {W L : ℝ} (hw : 0 < W) (hl : 0 < L)
    (v : ℝ → ℝ) (hv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt v ((W^2 - v t ^ 2)/L) (Ici 0) t)
    (pos : ∀ t ∈ Ici (0:ℝ), 0 ≤ v t) (lim : Tendsto v atTop (𝓝 W)) :
    Tendsto (fun t => way v t - W*t) atTop (𝓝 (L*(log (W+v 0) - log (W+W)))) := by
  let f (t : ℝ) := W*t - L * log (W + v t)
  have df : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt f (v t) (Ici 0) t := by
    intro t ht
    have hp := add_pos_of_pos_of_nonneg hw (pos t ht)
    have h := ((hasDerivWithinAt_id t (Ici 0)).const_mul W).sub
      ((((hv t ht).const_add W).log hp.ne').const_mul L)
    convert h using 1
    · rfl
    field_simp
    ring
  have lg := (tendsto_const_nhds (x := W) |>.add lim).log (by positivity)
  refine (tendsto_const_nhds (x := L) |>.mul
    ((tendsto_const_nhds (x := log (W + v 0))).sub lg)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hc : ContinuousOn v (Icc 0 t) :=
    fun x hx => (hv x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
  have fc : ContinuousOn f (Icc 0 t) :=
    fun x hx => (df x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
  have val := integral_eq_sub_of_hasDerivAt_of_le ht fc
    (fun x hx => (df x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
    (hc.intervalIntegrable_of_Icc ht)
  change L * (log (W+v 0) - log (W+v t)) = way v t - W*t
  rw [way, val]
  dsimp [f]
  ring

lemma gap {W L : ℝ} (hw : 0 < W) (hl : 0 < L)
    (v u : ℝ → ℝ) (hv : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt v ((W^2 - v t ^ 2)/L) (Ici 0) t)
    (hu : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt u ((W^2 - u t ^ 2)/L) (Ici 0) t)
    (h0 : v 0 = 0) (sep : ∀ t ∈ Ici (0:ℝ), 0 ≤ v t ∧ v t < u t)
    (lv : Tendsto v atTop (𝓝 W)) (lu : Tendsto u atTop (𝓝 W)) :
    StrictMonoOn (fun t => way u t - way v t) (Ici 0) ∧
    Tendsto (fun t => way u t - way v t) atTop (𝓝 (L * log (1 + u 0/W))) := by
  constructor
  · intro a ha b hb hab
    have cv : ContinuousOn v (Ici 0) := fun x hx => (hv x hx).continuousWithinAt
    have cu : ContinuousOn u (Ici 0) := fun x hx => (hu x hx).continuousWithinAt
    have sub : Icc a b ⊆ Ici 0 := fun x hx => le_trans ha hx.1
    have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (cv.mono sub) (cu.mono sub) (fun x hx => (sep x (sub ⟨hx.1.le,hx.2⟩)).2.le)
      ⟨a, left_mem_Icc.mpr hab.le, (sep a ha).2⟩
    have add (f : ℝ → ℝ) (cf : ContinuousOn f (Ici 0)) :
        way f a + (∫ x in a..b, f x) = way f b :=
      integral_add_adjacent_intervals
        ((cf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ha)
        ((cf.mono sub).intervalIntegrable_of_Icc hab.le)
    dsimp only
    linarith [add v cv, add u cu]
  · have pu : ∀ t ∈ Ici (0:ℝ), 0 ≤ u t := fun t ht => (sep t ht).1.trans (sep t ht).2.le
    have h := (offset hw hl u hu pu lu).sub (offset hw hl v hv (fun t ht => (sep t ht).1) lv)
    have hp := add_pos_of_pos_of_nonneg hw (pu 0 self_mem_Ici)
    rw [show 1 + u 0/W = (W+u 0)/W by field_simp, Real.log_div hp.ne' hw.ne']
    simpa only [h0, add_zero, sub_sub_sub_cancel_right, ← mul_sub] using h

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne3.Distance
