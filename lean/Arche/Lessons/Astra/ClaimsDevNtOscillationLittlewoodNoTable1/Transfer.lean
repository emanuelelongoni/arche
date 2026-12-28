import Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Weighted

namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Transfer

open Filter Real Chebyshev MeasureTheory Asymptotics
open scoped Topology

private lemma smaller {r : ℝ} (hr : 0 < r) (hu : r < 1/2) :
    Tendsto (fun x : ℝ => psi (x^r) / √x) atTop (𝓝 0) := by
  have h := (tendsto_psi_div_atTop.comp (tendsto_rpow_atTop hr)).mul
    (tendsto_rpow_neg_atTop (sub_pos.mpr hu))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp only [Function.comp_apply]
  rw [neg_sub, rpow_sub hx, sqrt_eq_rpow]
  have hp := Real.rpow_pos_of_pos hx r
  field_simp

/-- The square powers give one copy of √x; cubes and higher powers are smaller. -/
lemma squares :
    Tendsto (fun x : ℝ => (psi x - theta x) / √x) atTop (𝓝 1) := by
  have main : Tendsto (fun x : ℝ => psi (x ^ (2:ℝ)⁻¹) / √x) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sqrt_eq_rpow,one_div] using
      tendsto_psi_div_atTop.comp tendsto_sqrt_atTop
  have top := (main.add (smaller (r := (3:ℝ)⁻¹) (by norm_num) (by norm_num))).add
    (smaller (r := (5:ℝ)⁻¹) (by norm_num) (by norm_num))
  rw [add_zero,add_zero] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' main top
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg x)
    exact (le_add_of_nonneg_right (psi_nonneg _)).trans
      ((le_add_of_nonneg_right (psi_nonneg _)).trans (psi_sub_theta_ge_psi_add_psi_add_psi hx))
  · filter_upwards with x
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (psi_sub_theta_le_psi_add_psi_add_psi x) (sqrt_nonneg x)

/-- Abel summation with the main term subtracted. -/
lemma abel {x : ℝ} (hx : 2 ≤ x) :
    ((Nat.primeCounting ⌊x⌋₊ : ℝ) - (∫ t in (2:ℝ)..x, 1 / log t)) =
      (theta x - x) / log x + 2 / log 2 +
        ∫ t in (2:ℝ)..x, (theta t - t) / (t * log t ^ 2) := by
  have hl (t : ℝ) (ht : t ∈ Set.uIcc 2 x) : 1 < t := by
    rw [Set.uIcc_of_le hx] at ht
    linarith [ht.1]
  have hi : IntervalIntegrable (fun t => 1 / log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht' : t ≠ 0 := by linarith [hl t ht]
    have hp := (log_pos (hl t ht)).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hj : IntervalIntegrable (fun t => t / (t * log t ^ 2)) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht' : t ≠ 0 := by linarith [hl t ht]
    have hp := (log_pos (hl t ht)).ne'
    have hd : t * log t ^ 2 ≠ 0 := mul_ne_zero ht' (pow_ne_zero _ hp)
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hk : IntervalIntegrable (fun t => theta t / (t * log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr (integrableOn_theta_div_id_mul_log_sq x)
  have h : (∫ t in (2:ℝ)..x, 1 / log t - t / (t * log t ^ 2)) =
      x / log x - 2 / log 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t / log t) _ (hi.sub hj)
    intro t ht
    have ht' : t ≠ 0 := by linarith [hl t ht]
    have hp := (log_pos (hl t ht)).ne'
    convert (hasDerivAt_id' t).div (hasDerivAt_log ht') hp using 1
    field_simp
  rw [intervalIntegral.integral_sub hi hj] at h
  rw [primeCounting_eq_theta_div_log_add_integral hx]
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub hk hj]
  linarith

theorem of_weighted
    (weighted : Tendsto (fun x : ℝ =>
      (∫ t in (2:ℝ)..x, (theta t - t) / (t * log t ^ 2)) * log x / √x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (((Nat.primeCounting ⌊x⌋₊ : ℝ) -
      (∫ t in (2:ℝ)..x, 1 / log t)) * log x - psi x + x + √x) / √x) atTop (𝓝 0) := by
  have small : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
  have total := ((weighted.add (small.const_mul (2/log 2))).sub squares).add
    (tendsto_const_nhds (x := (1:ℝ)))
  norm_num at total
  apply total.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  rw [abel hx]
  have hl := (log_pos (show 1 < x by linarith)).ne'
  have hs : √x ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  field_simp
  ring

theorem transfer (h : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |∫ t in (2:ℝ)..x, (Chebyshev.psi t - t)| ≤ C * x * Real.sqrt x) :
    Tendsto (fun x : ℝ => (((Nat.primeCounting ⌊x⌋₊ : ℝ) -
      (∫ t in (2:ℝ)..x, 1 / Real.log t)) * Real.log x - Chebyshev.psi x + x + Real.sqrt x) /
        Real.sqrt x) atTop (𝓝 0) :=
  of_weighted (Weighted.weighted h)

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Transfer
