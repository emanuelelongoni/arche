import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Almost
open Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared
open Set MeasureTheory Filter Topology

private lemma fixed (q : ℝ) :
    (∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ block .fixed q n) ↔ q < 0 := by
  constructor
  · intro h
    by_contra! hq
    have hz : volume (Ico (0:ℝ) 1) = 0 := by
      apply measure_mono_null _ (ae_iff.mp h)
      intro x hx he
      obtain ⟨n, hn⟩ := he.exists
      exact hn ⟨hx.1, hx.2.trans_le (lower hq n)⟩
    simp at hz
  · intro hq
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 from by simp [ae_iff]] with x hx
    rcases hx.lt_or_gt with h | h
    · exact Eventually.of_forall fun _ he => h.not_ge he.1
    · filter_upwards [(decay hq).eventually (gt_mem_nhds h)] with n hn
      exact fun he => he.2.not_ge (le_of_lt hn)

private lemma moving (q : ℝ) :
    ∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ block .moving q n := by
  apply Eventually.of_forall
  intro x
  filter_upwards [base_top.eventually (eventually_gt_atTop x)] with n hn
  intro he
  exact hn.not_ge he.1

theorem almost
    (hc : ∀ a q : ℝ, (∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ block (.circle a) q n) ↔ q < -1)
    (m : Mode) (p q : ℝ) :
    (∀ᵐ x ∂volume, Tendsto (fun n => bar m p q n x) atTop (𝓝 0)) ↔ p < 0 ∨ escapes q m := by
  have he : (∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ block m q n) ↔ escapes q m := by
    cases m with
    | fixed => exact fixed q
    | moving => exact iff_true_intro (moving q)
    | circle a => exact hc a q
  rw [← he]
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hp => ?_
    filter_upwards [h] with x hx
    filter_upwards [hx.eventually (gt_mem_nhds zero_lt_one)] with n hn
    intro hm
    simp only [bar, indicator_of_mem hm] at hn
    exact (lower (le_of_not_gt hp) n).not_gt hn
  · rintro (hp | h)
    · apply Eventually.of_forall
      intro x
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (decay hp) ?_ ?_
      · intro n
        exact indicator_nonneg (fun _ _ => (positive p n).le) x
      · intro n
        by_cases hx : x ∈ block m q n
        · simp [bar, hx]
        · simpa [bar, hx] using (positive p n).le
    · filter_upwards [h] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun n hn =>
        (indicator_of_notMem hn (fun _ => power p n)).symm)

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Almost
