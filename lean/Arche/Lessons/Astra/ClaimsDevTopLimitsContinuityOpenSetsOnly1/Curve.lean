import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopLimitsContinuityOpenSetsOnly1.Curve

open Filter Set
open scoped Topology

/-- Every interval around 2 has a point to the right of 2 outside the preimage. -/
def Gap (f : ℝ → ℝ) (V : Set ℝ) : Prop :=
  2 ∈ f ⁻¹' V ∧
  (∀ a b : ℝ, a < 2 → 2 < b → ∃ x ∈ Ioo a b, 2 < x ∧ x ∉ f ⁻¹' V) ∧
  ¬ IsOpen (f ⁻¹' V)

private theorem gap {f : ℝ → ℝ} {c lo hi : ℝ} (lim : Tendsto f (𝓝[>] 2) (𝓝 c))
    (inside : f 2 ∈ Ioo lo hi) (outside : c < lo ∨ hi < c) : Gap f (Ioo lo hi) := by
  have avoid : ∀ᶠ x in 𝓝[>] (2 : ℝ), f x ∉ Ioo lo hi := by
    rcases outside with h | h
    · exact (lim.eventually (gt_mem_nhds h)).mono fun _ hx hV => hx.not_ge hV.1.le
    · exact (lim.eventually (lt_mem_nhds h)).mono fun _ hx hV => hx.not_ge hV.2.le
  have witness (a b : ℝ) (ha : a < 2) (hb : 2 < b) :
      ∃ x ∈ Ioo a b, 2 < x ∧ x ∉ f ⁻¹' Ioo lo hi :=
    ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb))).and
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and avoid)).exists
  refine ⟨inside, witness, fun h => ?_⟩
  obtain ⟨a,b,hab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds (show 2 ∈ f ⁻¹' Ioo lo hi from inside))
  obtain ⟨x,hx,_,miss⟩ := witness a b hab.1 hab.2
  exact miss (sub hx)

/-- m7, the curve of the reader's own. -/
theorem certificate (f : ℝ → ℝ) (c : ℝ) (left : ContinuousOn f (Iic 2))
    (right : ContinuousOn f (Ioi 2)) (lim : Tendsto f (𝓝[>] 2) (𝓝 c)) :
    (c = f 2 → ∀ V : Set ℝ, IsOpen V → IsOpen (f ⁻¹' V)) ∧
    (∀ lo hi : ℝ, f 2 ∈ Ioo lo hi → c < lo ∨ hi < c → Gap f (Ioo lo hi)) ∧
    (c ≠ f 2 → ∃ lo hi : ℝ, f 2 ∈ Ioo lo hi ∧ (c < lo ∨ hi < c) ∧ Gap f (Ioo lo hi)) := by
  refine ⟨?_, fun _ _ => gap lim, ?_⟩
  · intro eq V hV
    apply hV.preimage
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases lt_trichotomy x 2 with h | rfl | h
    · exact left.continuousAt (Iic_mem_nhds h)
    · rw [eq] at lim
      exact continuousAt_iff_continuous_left'_right'.mpr
        ⟨(left _ self_mem_Iic).mono Iio_subset_Iic_self, lim⟩
    · exact right.continuousAt (Ioi_mem_nhds h)
  · intro ne
    suffices ∃ lo hi : ℝ, f 2 ∈ Ioo lo hi ∧ (c < lo ∨ hi < c) by
      obtain ⟨lo,hi,h,o⟩ := this
      exact ⟨lo,hi,h,o,gap lim h o⟩
    rcases ne.lt_or_gt with h | h
    · obtain ⟨lo,hc,hf⟩ := exists_between h
      exact ⟨lo, f 2 + 1, ⟨hf, lt_add_one _⟩, Or.inl hc⟩
    · obtain ⟨hi,hf,hc⟩ := exists_between h
      exact ⟨f 2 - 1, hi, ⟨sub_one_lt _, hf⟩, Or.inr hc⟩

end Arche.Lessons.Astra.ClaimsDevTopLimitsContinuityOpenSetsOnly1.Curve
