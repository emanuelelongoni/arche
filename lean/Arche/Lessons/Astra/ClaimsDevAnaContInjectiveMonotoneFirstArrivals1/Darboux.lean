import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Darboux

open Set Filter Topology

/-- Each side on which there is a point supplies a barrier. -/
theorem m7 {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ} (hf : StrictMonoOn f I)
    (h : ∀ x ∈ I, ∀ y ∈ I, x < y → ∀ c ∈ Ioo (f x) (f y), ∃ z ∈ Ioo x y, f z = c) :
    ContinuousOn f I := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases left : ∃ y ∈ I, y < x
    · obtain ⟨y, hy, hyx⟩ := left
      obtain ⟨c, hc, hcx⟩ := exists_between (max_lt hl (hf hy hx hyx))
      obtain ⟨z, hz, he⟩ := h y hy x hx hyx c ⟨(le_max_right _ _).trans_lt hc, hcx⟩
      have hzi := hI.out hy hx (Ioo_subset_Icc_self hz)
      filter_upwards [eventually_mem_nhdsWithin,
        (lt_mem_nhds hz.2).filter_mono nhdsWithin_le_nhds] with w hw hzw
      exact ((le_max_left _ _).trans_lt hc).trans (he ▸ hf hzi hw hzw)
    · filter_upwards [eventually_mem_nhdsWithin] with w hw
      exact hl.trans_le (hf.monotoneOn hx hw (le_of_not_gt fun hwx => left ⟨w, hw, hwx⟩))
  · intro r hr
    by_cases right : ∃ y ∈ I, x < y
    · obtain ⟨y, hy, hxy⟩ := right
      obtain ⟨c, hxc, hc⟩ := exists_between (lt_min hr (hf hx hy hxy))
      obtain ⟨z, hz, he⟩ := h x hx y hy hxy c ⟨hxc, hc.trans_le (min_le_right _ _)⟩
      have hzi := hI.out hx hy (Ioo_subset_Icc_self hz)
      filter_upwards [eventually_mem_nhdsWithin,
        (gt_mem_nhds hz.1).filter_mono nhdsWithin_le_nhds] with w hw hwz
      exact (hf hw hzi hwz).trans (he.symm ▸ hc.trans_le (min_le_left _ _))
    · filter_upwards [eventually_mem_nhdsWithin] with w hw
      exact (hf.monotoneOn hw hx (le_of_not_gt fun hxw => right ⟨w, hw, hxw⟩)).trans_lt hr

/-- If the middle value passes the last value, the last value is taken twice.
Similarly a dip below the first value would repeat that first value. -/
private theorem rising {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hi : InjOn f (Icc a b)) (he : f a < f b)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
      ∀ c ∈ Ioo (f x) (f y), ∃ z ∈ Ioo x y, f z = c) :
    StrictMonoOn f (Icc a b) ∧ ContinuousOn f (Icc a b) := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have below (x : ℝ) (hx : x ∈ Icc a b) (hxb : x < b) : f x < f b := by
    rcases hx.1.eq_or_lt with rfl | hax
    · exact he
    apply lt_of_not_ge
    intro hbx
    have hlt : f b < f x := hbx.lt_of_ne (fun e => hxb.ne (hi hx hb e.symm))
    obtain ⟨z, hz, ez⟩ := h a ha x hx hax (f b) ⟨he, hlt⟩
    exact (hz.2.trans hxb).ne (hi ⟨hz.1.le, (hz.2.trans hxb).le⟩ hb ez)
  have mono : StrictMonoOn f (Icc a b) := by
    intro x hx y hy hxy
    have hxb := below x hx (hxy.trans_le hy.2)
    rcases hy.2.eq_or_lt with rfl | hyb
    · exact hxb
    apply lt_of_not_ge
    intro hyx
    have hlt : f y < f x := hyx.lt_of_ne (fun e => hxy.ne (hi hx hy e.symm))
    obtain ⟨z, hz, ez⟩ := h y hy b hb hyb (f x) ⟨hlt, hxb⟩
    exact (hxy.trans hz.1).ne (hi hx ⟨hy.1.trans hz.1.le, hz.2.le⟩ ez.symm)
  exact ⟨mono, m7 inferInstance mono h⟩

noncomputable def exchange : ℝ → ℝ := Equiv.swap (1 / 3 : ℝ) (2 / 3)

theorem m8 :
    (∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, InjOn f (Icc a b) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
        ∀ c ∈ Ioo (f x) (f y) ∪ Ioo (f y) (f x), ∃ z ∈ Ioo x y, f z = c) →
      (StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) ∧ ContinuousOn f (Icc a b)) ∧
    BijOn exchange (Icc 0 1) (Icc 0 1) ∧ ¬ ContinuousWithinAt exchange (Icc 0 1) (1 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab f hi h
    have ne : f a ≠ f b := fun e => hab.ne
      (hi (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) e)
    rcases ne.lt_or_gt with he | he
    · obtain ⟨mono, cont⟩ := rising hab hi he
        (fun x hx y hy hxy c hc => h x hx y hy hxy c (.inl hc))
      exact ⟨.inl mono, cont⟩
    · have hneg : InjOn (fun x => -f x) (Icc a b) :=
        fun _ hx _ hy e => hi hx hy (neg_injective e)
      obtain ⟨mono, cont⟩ := rising hab hneg (neg_lt_neg he) (by
        intro x hx y hy hxy c hc
        obtain ⟨z, hz, ez⟩ := h x hx y hy hxy (-c)
          (.inr ⟨lt_neg.mpr hc.2, neg_lt.mpr hc.1⟩)
        exact ⟨z, hz, by simp [ez]⟩)
      exact ⟨.inr (fun _ hx _ hy hxy => neg_lt_neg_iff.mp (mono hx hy hxy)),
        by simpa using cont.neg⟩
  · have maps : MapsTo exchange (Icc 0 1) (Icc 0 1) := by
      intro x hx
      by_cases h : x = 1 / 3
      · rw [h, exchange, Equiv.swap_apply_left]
        norm_num
      by_cases h' : x = 2 / 3
      · rw [h', exchange, Equiv.swap_apply_right]
        norm_num
      rwa [exchange, Equiv.swap_apply_of_ne_of_ne h h']
    exact ⟨maps, (Equiv.swap (1 / 3 : ℝ) (2 / 3)).injective.injOn,
      fun y hy => ⟨exchange y, maps hy, Equiv.swap_apply_self _ _ _⟩⟩
  · intro hc
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp hc (1 / 3) (by norm_num)
    obtain ⟨x, hx, hx'⟩ := exists_between
      (max_lt (by norm_num : (0 : ℝ) < 1 / 3) (sub_lt_self (1 / 3 : ℝ) hδ))
    have bx := (le_max_right _ _).trans_lt hx
    have hdist : dist x (1 / 3) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx')]
      linarith
    have hh := h (x := x) ⟨(le_max_left _ _).trans hx.le, by linarith⟩ hdist
    rw [exchange, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx'.ne
      (by linarith), Real.dist_eq, abs_lt] at hh
    linarith [hh.1]

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals1.Darboux
