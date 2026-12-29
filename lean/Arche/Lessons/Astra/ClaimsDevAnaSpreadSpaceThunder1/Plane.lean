import Mathlib
open Set Real Metric MeasureTheory Filter
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Plane
noncomputable section

abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev disc := ball (0:P) 1
def kernel (x : P) (t : ℝ) (y : P) := 1 / (2*π*√(t^2 - ‖x-y‖^2))
def sound (x : P) (t : ℝ) := ∫ y in disc, kernel x t y

private lemma strict {f g : P → ℝ} (hf : IntegrableOn f disc) (hg : IntegrableOn g disc)
    (h : ∀ y ∈ disc, f y < g y) : (∫ y in disc, f y) < ∫ y in disc, g y := by
  rw [← sub_pos, ← integral_sub hg hf]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hg.sub hf)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (sub_pos.mpr (h y hy)).le
  · have hd : 0 < volume disc := by
      rw [EuclideanSpace.volume_ball_fin_two]
      positivity
    exact hd.trans_le (measure_mono fun y hy => ⟨(sub_pos.mpr (h y hy)).ne',hy⟩)

private lemma area (a : ℝ) :
    (∫ _y in disc, 1/(2*π*a)) = 1/(2*a) := by
  rw [setIntegral_const, measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp [pi_pos.le]
  field_simp

private lemma bounds (x : P) (hx : ‖x‖ = 3) {t : ℝ} (ht : 4 < t) :
    1 / (2 * √(t^2 - 4)) < sound x t ∧ sound x t < 1 / (2 * √(t^2 - 16)) := by
  have h4 : 0 < t^2 - 4 := by nlinarith
  have h16 : 0 < t^2 - 16 := by nlinarith
  have hpos (y : P) (hy : y ∈ closedBall (0:P) 1) : 0 < t^2 - ‖x-y‖^2 := by
    rw [mem_closedBall, dist_zero_right] at hy
    nlinarith [norm_sub_le x y, norm_nonneg (x-y)]
  have hi : IntegrableOn (kernel x t) disc := by
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_)
      ball_subset_closedBall
    unfold kernel
    have hc : Continuous (fun y : P => 2*π*√(t^2-‖x-y‖^2)) := by fun_prop
    refine continuousOn_const.div hc.continuousOn ?_
    intro y hy
    have := hpos y hy
    change 2*π*√(t^2-‖x-y‖^2) ≠ 0
    positivity
  have hd (y : P) (hy : y ∈ disc) : 4 < ‖x-y‖^2 ∧ ‖x-y‖^2 < 16 := by
    rw [mem_ball,dist_zero_right] at hy
    constructor <;> nlinarith [norm_sub_le x y,norm_nonneg (x-y),norm_sub_norm_le x y]
  rw [← area, ← area]
  constructor
  · refine strict (integrableOn_const (by finiteness)) hi ?_
    intro y hy
    have := hpos y (ball_subset_closedBall hy)
    unfold kernel
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt this.le (by linarith [(hd y hy).1])) (by positivity)
  · refine strict hi (integrableOn_const (by finiteness)) ?_
    intro y hy
    unfold kernel
    apply one_div_lt_one_div_of_lt (by positivity)
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt h16.le (by linarith [(hd y hy).2])) (by positivity)

private lemma limit (a : ℝ) :
    Tendsto (fun t : ℝ => t * (1 / (2*√(t^2-a)))) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun t : ℝ => 1-a/t^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := a)).div_atTop (tendsto_pow_atTop (n := 2) (by decide)))
  have hl : Tendsto (fun t : ℝ => 1 / (2*√(1-a/t^2))) atTop (𝓝 (1/2)) := by
    simpa only [Real.sqrt_one,mul_one] using! (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (2:ℝ))).mul h.sqrt) (by norm_num)
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), (tendsto_pow_atTop (α := ℝ)
    (n := 2) (by decide)).eventually (eventually_gt_atTop a)] with t ht ha
  have hs : 0 < t^2-a := sub_pos.mpr ha
  rw [show 1-a/t^2 = (t^2-a)/t^2 by field_simp, sqrt_div hs.le, Real.sqrt_sq ht.le]
  field_simp

theorem certificate (x : P) (hx : ‖x‖ = 3) :
    (∀ t : ℝ, 4 < t → 1 / (2 * √(t^2 - 4)) < sound x t ∧
      sound x t < 1 / (2 * √(t^2 - 16))) ∧
    Tendsto (fun t => t * sound x t) atTop (𝓝 (1/2)) := by
  refine ⟨fun _ ht => bounds x hx ht, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (limit 4) (limit 16) ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (4:ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left (bounds x hx ht).1.le (by linarith)
  · filter_upwards [eventually_gt_atTop (4:ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left (bounds x hx ht).2.le (by linarith)

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder1.Plane
