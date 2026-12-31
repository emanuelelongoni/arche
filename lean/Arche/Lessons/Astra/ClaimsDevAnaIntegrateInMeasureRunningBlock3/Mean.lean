import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared
import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Size

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Mean

open Set MeasureTheory Filter Topology
open Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared
open Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Size

private lemma width_nn (m : Mode) (q : ℝ) (n : ℕ) : 0 ≤ width m q n := by
  cases m <;> simp [width, (positive q n).le]

lemma mass (m : Mode) (p q : ℝ) (n : ℕ) :
    (∫ x, bar m p q n x) = power p n * width m q n := by
  rw [bar, integral_indicator_const _ (size m q n).1, measureReal_def,
    (size m q n).2, ENNReal.toReal_ofReal (width_nn m q n), smul_eq_mul, mul_comm]

private lemma level (m : Mode) (p q : ℝ) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    {x | ε ≤ |bar m p q n x|} = if ε ≤ power p n then block m q n else ∅ := by
  ext x
  by_cases hx : x ∈ block m q n <;> split <;>
    simp_all [bar, abs_of_pos (positive p n), he.not_ge]

theorem mean (m : Mode) (p q : ℝ) :
    (Tendsto (fun n => ∫ x, |bar m p q n x|) atTop (𝓝 0) ↔ vanishes m p q) ∧
    (TendstoInMeasure volume (bar m p q) atTop (fun _ => 0) ↔
      p < 0 ∨ Tendsto (width m q) atTop (𝓝 0)) := by
  constructor
  · have nn (n : ℕ) (x : ℝ) : 0 ≤ bar m p q n x :=
      indicator_nonneg (fun _ _ => (positive p n).le) _
    simp only [abs_of_nonneg (nn _ _), mass, vanishes]
  · simp only [tendstoInMeasure_iff_norm, sub_zero, Real.norm_eq_abs]
    constructor
    · intro h
      refine or_iff_not_imp_left.mpr fun hp => ?_
      have ht := h 1 one_pos
      simp only [level m p q _ one_pos, ite_eq_left (lower (le_of_not_gt hp) _), (size m q _).2] at ht
      simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal (width_nn m q _)]
        using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    · rintro (hp | hw) ε he
      · apply tendsto_const_nhds.congr'
        filter_upwards [(decay hp).eventually (gt_mem_nhds he)] with n hn
        rw [level m p q n he, ite_eq_right (not_le.mpr hn), measure_empty]
      · have ht := ENNReal.tendsto_ofReal hw
        rw [ENNReal.ofReal_zero] at ht
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
          (fun _ => bot_le) ?_
        intro n
        dsimp only
        rw [level m p q n he]
        split
        · exact (size m q n).2.le
        · simp

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Mean
