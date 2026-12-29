import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Films

open MeasureTheory Set

theorem certificate (U V : ℝ → ℝ → ℝ)
    (ul : ∀ x t, 0 ≤ t → x < (1+t)/2 → U x t = 1)
    (ur : ∀ x t, 0 ≤ t → (1+t)/2 < x → U x t = 0)
    (vl : ∀ x t, 1 ≤ t → x < 1+(t-1)/2 → V x t = 1)
    (vr : ∀ x t, 1 ≤ t → 1+(t-1)/2 < x → V x t = 0)
    (l : ∀ x, x ≤ 0 → V x 0 = 1)
    (m : ∀ x, x ∈ Icc (0:ℝ) 1 → V x 0 = 1-x)
    (r : ∀ x, 1 ≤ x → V x 0 = 0) :
    (∀ t, 1 ≤ t → (1+t)/2 = 1+(t-1)/2 ∧ ∀ x, x ≠ (1+t)/2 → U x t = V x t) ∧
    (∫ x : ℝ, |U x 0 - V x 0|) = 1/4 := by
  constructor
  · intro t ht
    refine ⟨by ring, ?_⟩
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [ul x t (by linarith) h, vl x t ht (by linarith)]
    · rw [ur x t (by linarith) h, vr x t ht (by linarith)]
  let f := fun x => |U x 0 - V x 0|
  have hs : Function.support f ⊆ Ioc (0:ℝ) 1 := by
    intro x hx
    change |U x 0 - V x 0| ≠ 0 at hx
    constructor
    · by_contra! h
      simp [ul x 0 le_rfl (by linarith), l x h] at hx
    · by_contra! h
      simp [ur x 0 le_rfl (by linarith), r x h.le] at hx
  let g := fun x : ℝ => min x (1-x)
  have hg : Continuous g := continuous_id.min (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  calc
    _ = ∫ x in (0:ℝ)..1, g x := by
      apply intervalIntegral.integral_congr_ae
      have away : ∀ᵐ x : ℝ, x ≠ 1/2 := by simp [MeasureTheory.ae_iff]
      filter_upwards [away] with x hx h
      rw [uIoc_of_le zero_le_one] at h
      dsimp [f, g]
      rw [m x ⟨h.1.le,h.2⟩]
      rcases lt_or_gt_of_ne hx with a | a
      · rw [ul x 0 le_rfl (by linarith), min_eq_left (by linarith), abs_of_nonneg (by linarith [h.1])]
        ring
      · rw [ur x 0 le_rfl (by linarith), min_eq_right (by linarith), abs_of_nonpos (by linarith [h.2])]
        ring
    _ = (∫ x in (0:ℝ)..1/2, x) + ∫ x in (1/2:ℝ)..1, 1-x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 (1/2) (μ := volume)) (hg.intervalIntegrable _ 1)]
      congr 1
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
        exact min_eq_left (by linarith [hx.2])
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
        exact min_eq_right (by linarith [hx.1])
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _), integral_id, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      norm_num

end Arche.Lessons.Astra.ClaimsDevAnaSpreadShockTwoFilms1.Films
