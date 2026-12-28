import Mathlib

namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Ray

open MeasureTheory Set Filter Real
open scoped ContDiff Topology

private lemma int {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (hs : 0 ≤ s)
    (hp : ∀ t ∈ Icc 0 s, 0 < g t) :
    IntervalIntegrable (fun t => (g t)⁻¹) volume 0 s := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hs]
  exact hg.continuousOn.inv₀ (fun t ht => (hp t ht).ne')

/-- At a finite endpoint, the primitive dominates a logarithm. -/
theorem blowup (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (R : ℝ) (hR : 0 < R)
    (hr : g R ≤ 0) (hp : ∀ t ∈ Ico 0 R, 0 < g t) :
    Tendsto (fun s => ∫ t in (0:ℝ)..s, (g t)⁻¹) (𝓝[<] R) atTop := by
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (0:ℝ) R) isCompact_Icc
  let C := (K:ℝ) + 1
  have cp : 0 < C := by unfold C; positivity
  have hdist : Tendsto (fun s => R-s) (𝓝[<] R) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := R)).sub
        (show Tendsto (fun t : ℝ => t) (𝓝[<] R) (𝓝 R) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs using mem_Ioi.mpr (sub_pos.mpr (mem_Iio.mp hs))
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hdist
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hlog.eventually_le_atBot (log R - C*b),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR), self_mem_nhdsWithin] with s h hs hsr
  change log (R-s) ≤ _ at h
  change 0 < s at hs
  change s < R at hsr
  have hi : IntervalIntegrable (fun t => C⁻¹ * (R-t)⁻¹) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.le]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      fun t ht => (sub_pos.mpr (ht.2.trans_lt hsr)).ne')
  have hj := int hg.continuous hs.le (fun t ht => hp t ⟨ht.1,ht.2.trans_lt hsr⟩)
  refine le_trans ?_ (intervalIntegral.integral_mono_on hs.le hi hj ?_)
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹), sub_zero,
      integral_inv_of_pos (sub_pos.mpr hsr) hR, Real.log_div hR.ne' (sub_pos.mpr hsr).ne',
      ← div_eq_inv_mul, le_div_iff₀ cp]
    linarith
  · intro t ht
    have htR := ht.2.trans_lt hsr
    have hl := hK.dist_le_mul R ⟨hR.le, le_rfl⟩ t ⟨ht.1,htR.le⟩
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr htR)] at hl
    rw [← mul_inv]
    exact inv_anti₀ (hp t ⟨ht.1,htR⟩) (by
      unfold C
      linarith [neg_le_abs (g R - g t)])

theorem onto (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (h0 : 0 < g 0) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, (∀ t ∈ Set.Icc (0:ℝ) s, 0 < g t) ∧
      (1 + (∫ t in (0:ℝ)..s, (g t)⁻¹)^2)*s = 1 := by
  let F (s : ℝ) := (1 + (∫ t in (0:ℝ)..s, (g t)⁻¹)^2)*s
  suffices ∃ r ∈ Icc (0:ℝ) 1, (∀ t ∈ Icc (0:ℝ) r, 0 < g t) ∧ 1 ≤ F r by
    obtain ⟨r,hr,hp,hF⟩ := this
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (int hg.continuous hr.1 hp) left_mem_uIcc
    rw [uIcc_of_le hr.1] at hc
    have cf : ContinuousOn F (Icc 0 r) :=
      (continuousOn_const.add (hc.pow 2)).mul continuousOn_id
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hr.1 cf (show (1:ℝ) ∈ Icc (F 0) (F r)
      from ⟨by simp [F], hF⟩)
    exact ⟨s,⟨hs.1,hs.2.trans hr.2⟩,fun t ht => hp t ⟨ht.1,ht.2.trans hs.2⟩,he⟩
  by_cases hn : (Icc (0:ℝ) 1 ∩ {t | g t ≤ 0}).Nonempty
  · obtain ⟨R,⟨⟨hR,hR1⟩,hr⟩,hmin⟩ := (isCompact_Icc.inter_right
      (isClosed_le hg.continuous continuous_const)).exists_isLeast hn
    have hpos : 0 < R := hR.lt_of_ne (by rintro rfl; exact h0.not_ge hr)
    have hp (t) (ht : t ∈ Ico 0 R) : 0 < g t :=
      lt_of_not_ge fun e => ht.2.not_ge (hmin ⟨⟨ht.1,ht.2.le.trans hR1⟩,e⟩)
    have hb := blowup g hg R hpos hr hp
    have hu : Tendsto F (𝓝[<] R) atTop := by
      have ht : Tendsto (fun s => (∫ t in (0:ℝ)..s, (g t)⁻¹)^2) (𝓝[<] R) atTop := by
        simp only [sq]
        exact hb.atTop_mul_atTop₀ hb
      have hh : Tendsto (fun s => 1 + (∫ t in (0:ℝ)..s, (g t)⁻¹)^2) (𝓝[<] R) atTop :=
        tendsto_atTop_mono (fun s => le_add_of_nonneg_left zero_le_one) ht
      exact hh.atTop_mul_pos hpos (show Tendsto (fun s : ℝ => s) (𝓝[<] R) (𝓝 R)
        from nhdsWithin_le_nhds)
    have ha : ∀ᶠ r in 𝓝[<] R, 0 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos)
    have hz : ∀ᶠ r in 𝓝[<] R, r < R := self_mem_nhdsWithin
    obtain ⟨r,hrF,hr0,hrR⟩ := ((hu.eventually_ge_atTop 1).and (ha.and hz)).exists
    exact ⟨r,⟨hr0.le,hrR.le.trans hR1⟩,fun t ht => hp t ⟨ht.1,ht.2.trans_lt hrR⟩,hrF⟩
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,fun t ht => lt_of_not_ge fun h => hn ⟨t,ht,h⟩,?_⟩
    simp [F,sq_nonneg]

end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Ray
