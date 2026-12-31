import Mathlib

open Real Set MeasureTheory
open scoped Interval

namespace Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing2.Swing

noncomputable section

def swing (α s : ℝ) : ℝ := α * cos (2 * π * s)
def mean (α : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, cos (swing α s)

def relativeAngle (α : ℝ) (N : ℕ) (t : ℝ) : ℝ := arccos (cos (swing α (N*t)))

private theorem strictly_decreasing : StrictAntiOn mean (Icc 0 π) := by
  intro a ha b hb hab
  have hc : ∀ α : ℝ, Continuous (fun t => cos (swing α t)) := by
    intro α
    unfold swing
    fun_prop
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (hc b).continuousOn (hc a).continuousOn
  · intro t _
    have hle (x : ℝ) (hx : 0 ≤ x) : |swing x t| = x * |cos (2*π*t)| := by
      rw [swing, abs_mul, abs_of_nonneg hx]
    have hbp : b * |cos (2*π*t)| ≤ π :=
      (mul_le_of_le_one_right hb.1 (abs_cos_le_one _)).trans hb.2
    have hab' : a * |cos (2*π*t)| ≤ b * |cos (2*π*t)| :=
      mul_le_mul_of_nonneg_right hab.le (abs_nonneg _)
    have h := cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg ha.1 (abs_nonneg _)) hbp hab'
    rw [← hle b hb.1, ← hle a ha.1, cos_abs, cos_abs] at h
    exact h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa [swing] using cos_lt_cos_of_nonneg_of_le_pi ha.1 hb.2 hab

private theorem peak (a : ℝ) (ha : a ∈ Ioo 0 π) (N : ℕ) :
    IsGreatest ((relativeAngle a N) '' Icc 0 1) a := by
  have h (t : ℝ) : relativeAngle a N t = a * |cos (2*π*(N*t))| := by
    have hle : a * |cos (2*π*(N*t))| ≤ π :=
      (mul_le_of_le_one_right ha.1.le (abs_cos_le_one _)).trans ha.2.le
    have e : |swing a (N*t)| = a * |cos (2*π*(N*t))| := by
      rw [swing, abs_mul, abs_of_pos ha.1]
    unfold relativeAngle
    rw [← cos_abs (swing a (N*t)), e, arccos_cos (mul_nonneg ha.1.le (abs_nonneg _)) hle]
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  rw [h]
  exact mul_le_of_le_one_right ha.1.le (abs_cos_le_one _)

theorem ten_times_as_many (α β : ℝ) (ha : α ∈ Ioo 0 π) (hb : β ∈ Ioo 0 π)
    (hua : mean α = 1/2) (hub : mean β = 1/2) :
    ∃ a : ℝ, IsGreatest (relativeAngle α 20 '' Icc 0 1) a ∧
      IsGreatest (relativeAngle β 200 '' Icc 0 1) a := by
  have he : α = β := strictly_decreasing.injOn (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)
    (hua.trans hub.symm)
  exact ⟨α, peak α ha 20, he.symm ▸ peak β hb 200⟩

end

end Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing2.Swing
