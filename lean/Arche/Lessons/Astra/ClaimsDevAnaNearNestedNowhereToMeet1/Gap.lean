import Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Gap
open Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared Filter Topology Set

noncomputable def gap (f : ℝ → ℝ) (n : ℕ) :=
  sSup ((fun x => |f x - evening n x|) '' spanI)

lemma zero_mem : (0:ℝ) ∈ spanI := by norm_num [spanI]

lemma attained (f : ℝ → ℝ) (hc : ContinuousOn f spanI) (n : ℕ) :
    IsGreatest ((fun x => |f x - evening n x|) '' spanI) (gap f n) := by
  have he : Continuous (evening n) := cont _ _
  have cp : IsCompact spanI := isCompact_Icc
  obtain ⟨x,hx,hmax⟩ := cp.exists_isMaxOn ⟨0,zero_mem⟩ (hc.sub he.continuousOn).abs
  have h : IsGreatest ((fun x => |f x - evening n x|) '' spanI) |f x - evening n x| := by
    refine ⟨⟨x,hx,rfl⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy
  rw [gap,h.csSup_eq]
  exact h

theorem largest (f : ℝ → ℝ) (hc : ContinuousOn f spanI) (hm : MonotoneOn f spanI)
    (hr : MapsTo f spanI (Icc 0 1)) :
    (∀ n, IsGreatest ((fun x => |f x - evening n x|) '' spanI) (gap f n)) ∧
    Tendsto (gap f) atTop (𝓝 (max (f 0) (1 - f 0))) ∧
    1/2 ≤ max (f 0) (1 - f 0) := by
  refine ⟨attained f hc, ?_, ?_⟩
  · have hw : ∀ᶠ n in atTop, width n ∈ spanI :=
      tend.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
    have conv : Tendsto (fun n => f (width n)) atTop (𝓝 (f 0)) :=
      (hc 0 zero_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tend,hw⟩)
    have l : Tendsto (fun n => max (f 0) (1-f (width n))) atTop (𝓝 (max (f 0) (1-f 0))) :=
      tendsto_const_nhds.max (tendsto_const_nhds.sub conv)
    have u : Tendsto (fun n => max (f (width n)) (1-f 0)) atTop (𝓝 (max (f 0) (1-f 0))) :=
      conv.max tendsto_const_nhds
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [hw] with n hn
      have h := (attained f hc n).2
      apply max_le
      · have z : |f 0 - evening n 0| ≤ gap f n := h ⟨0,zero_mem,rfl⟩
        simpa [left n le_rfl, abs_of_nonneg (hr zero_mem).1] using z
      · have w : |f (width n) - evening n (width n)| ≤ gap f n := h ⟨width n,hn,rfl⟩
        rw [right n le_rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hr hn).2)] at w
        exact w
    · filter_upwards [hw] with n hn
      obtain ⟨x,hx,e⟩ := (attained f hc n).1
      rw [← e]
      have b : 0 ≤ evening n x ∧ evening n x ≤ 1 := bounds _ _ _
      apply abs_sub_le_iff.mpr
      constructor
      · apply le_trans _ (le_max_left _ _)
        rcases le_total x (width n) with hs|hs
        · exact (sub_le_self _ b.1).trans (hm hx hn hs)
        · rw [right n hs]
          exact (sub_nonpos.mpr (hr hx).2).trans (hr hn).1
      · apply le_trans _ (le_max_right _ _)
        rcases le_total 0 x with hs|hs
        · exact sub_le_sub b.2 (hm zero_mem hx hs)
        · rw [left n hs]
          exact (sub_nonpos.mpr (hr hx).1).trans (sub_nonneg.mpr (hr zero_mem).2)
  · linarith [le_max_left (f 0) (1 - f 0), le_max_right (f 0) (1 - f 0)]
end Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Gap
