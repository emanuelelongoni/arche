import Mathlib
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Squares

noncomputable def bar (n : ℕ) : ℝ → ℝ := (Icc (0:ℝ) n).indicator fun _ => 1 / (n:ℝ)

lemma areas (n : ℕ) (hn : 0 < n) :
    (∫ x, |bar n x| ^ 2) = 1/(n:ℝ) ∧ (∫ x, |bar n x|) = 1 := by
  have h (k : ℕ) : (∫ x, |bar n x| ^ (k+1)) = (n:ℝ) * (1/(n:ℝ))^(k+1) := by
    have e : (fun x => |bar n x| ^ (k+1)) =
        (Icc (0:ℝ) n).indicator (fun _ => (1/(n:ℝ))^(k+1)) := by
      ext x
      by_cases hx : x ∈ Icc (0:ℝ) n <;> simp [bar,hx,abs_of_nonneg]
    rw [e,integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by positivity), sub_zero, smul_eq_mul]
  constructor
  · rw [h 1]; norm_num; field_simp
  · simpa [show (n:ℝ) ≠ 0 by positivity] using h 0

theorem certificate {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (g : X → ℝ)
    (hm : ∀ n, AEMeasurable (fun x => ‖f n x - g x‖ₑ) μ) :
    (Tendsto (fun n => ∫⁻ x, ‖f n x - g x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫ x, |bar n x| ^ 2) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n => ∫ x, |bar n x|) atTop (𝓝 0) := by
  refine ⟨fun h => ?_, tendsto_one_div_atTop_nhds_zero_nat.congr' ?_, fun ht => ?_⟩
  · have ht := (ENNReal.continuous_rpow_const (y := (1:ℝ)/2)).continuousAt.tendsto.comp h
    have hu := ENNReal.Tendsto.mul_const (b := (μ univ) ^ ((1:ℝ)/2)) ht
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)))
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2), zero_mul] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le) fun n => ?_
    have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hm n) (aemeasurable_const (b := (1:ℝ≥0∞)))
    simpa [ENNReal.rpow_two] using hb
  · filter_upwards [eventually_gt_atTop 0] with n hn using (areas n hn).1.symm
  · have ho : Tendsto (fun n => ∫ x, |bar n x|) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn using (areas n hn).2.symm
    exact one_ne_zero (tendsto_nhds_unique ho ht)

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Squares
