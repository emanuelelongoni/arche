import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.AnaDensityAnalysis2.Shared

open MeasureTheory Filter Set

private theorem third (s : Set ℝ) :
    volume ((· / 3) '' s) = ENNReal.ofReal (1 / 3) * volume s := by
  have he : (· / 3) '' s = (· * 3) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hy
    · intro hx
      exact ⟨x * 3, hx, mul_div_cancel_right₀ _ (by norm_num)⟩
  rw [he, Real.volume_preimage_mul_right (by norm_num), abs_of_pos (by positivity), one_div]

theorem stage (n : ℕ) : volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3 : ℝ)^n) := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    rw [preCantorSet_succ]
    refine (measure_union_le _ _).trans ?_
    have he : (fun x : ℝ => (2 + x) / 3) '' preCantorSet n =
        (· / 3) '' ((2 + ·) '' preCantorSet n) := by rw [image_image]
    rw [he, third, third, image_add_left, measure_preimage_add, ← add_mul,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 3 + 1 / 3 : ℝ) = 2 / 3 by norm_num, pow_succ',
      ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right ih _

theorem null : volume cantorSet = 0 := by
  have h := ENNReal.tendsto_ofReal
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num))
  rw [ENNReal.ofReal_zero] at h
  refine le_antisymm (ge_of_tendsto' h ?_) bot_le
  intro n
  exact (measure_mono (iInter_subset preCantorSet n)).trans (stage n)

end Arche.Lessons.Astra.AnaDensityAnalysis2.Shared
