import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Size

open Set MeasureTheory Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared

/-- After subtracting the integer part of the start, an interval of length
at most one has at most two pieces in the fundamental interval. -/
private lemma wrapped (a w : ℝ) (hw : w ≤ 1) :
    let S := Ico (0 : ℝ) 1 ∩ {x | ∃ k : ℤ, x+k ∈ Ico a (a+w)}
    MeasurableSet S ∧ volume S = ENNReal.ofReal w := by
  intro S
  let j := ⌊a⌋
  let r := a - (j : ℝ)
  have hr : 0 ≤ r := sub_nonneg.mpr (Int.floor_le a)
  have hr' : r < 1 := by unfold r j; linarith [Int.lt_floor_add_one a]
  have split : S = Ico r (min 1 (r+w)) ∪ Ico 0 (r+w-1) := by
    ext x
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_union, mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨⟨hx, hx'⟩, k, hk, hk'⟩
      have lo : j ≤ k := by
        by_contra! h
        have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
        unfold r at hr
        linarith
      have hi : k ≤ j+1 := by
        by_contra! h
        have h1 : (j : ℝ) + 2 ≤ k := by exact_mod_cast (show j + 2 ≤ k by omega)
        unfold r at hr'
        linarith
      rcases (show k = j ∨ k = j + 1 by omega) with rfl | rfl
      · left
        unfold r
        exact ⟨by linarith, hx', by linarith⟩
      · push_cast at hk'
        right
        unfold r
        exact ⟨hx, by linarith⟩
    · rintro (⟨hx, hx', hxw⟩ | ⟨hx, hxw⟩)
      · refine ⟨⟨hr.trans hx, hx'⟩, j, ?_⟩
        unfold r at hx hxw
        constructor <;> linarith
      · refine ⟨⟨hx, by linarith⟩, j+1, ?_⟩
        push_cast
        unfold r at hr' hxw
        constructor <;> linarith
  have dis : Disjoint (Ico r (min 1 (r+w))) (Ico 0 (r+w-1)) := by
    rw [Set.disjoint_left]
    intro x h g
    linarith [h.1, g.2]
  rw [split, measure_union dis measurableSet_Ico, Real.volume_Ico, Real.volume_Ico, sub_zero]
  refine ⟨measurableSet_Ico.union measurableSet_Ico, ?_⟩
  rcases le_total (r+w) 1 with h | h
  · rw [min_eq_right h, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero, add_sub_cancel_left]
  · rw [min_eq_left h, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

theorem size (m : Mode) (q : ℝ) (n : ℕ) :
    MeasurableSet (block m q n) ∧ volume (block m q n) = ENNReal.ofReal (width m q n) := by
  cases m with
  | fixed => exact ⟨measurableSet_Ico, by simp [block, width, Real.volume_Ico]⟩
  | moving => exact ⟨measurableSet_Ico, by simp [block, width, Real.volume_Ico]⟩
  | circle a =>
    have step : H a q (n+1) = H a q n + min 1 (power q n) := by
      rw [H, H, Finset.sum_range_succ, add_assoc]
    simp only [block, width, step]
    exact wrapped _ _ (min_le_left _ _)

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Size
