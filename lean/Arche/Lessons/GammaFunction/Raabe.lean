import Mathlib
open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Raabe

open intervalIntegral
open scoped Interval
noncomputable def L (x : ℝ) := log (Gamma x)
noncomputable def S (x : ℝ) := log (sin (π*x))

lemma intL : IntervalIntegrable L volume 0 1 := by
  have hc : ContinuousOn (fun x : ℝ => log (Gamma (x+1))) [[(0:ℝ),1]] := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have h : 0 < x+1 := by linarith [hx.1]
    have d := Real.differentiableAt_Gamma (s := x+1) (fun n => by
      have : 0 ≤ (n:ℝ) := by positivity
      linarith)
    have e : ContinuousAt (fun y : ℝ => y+1) x := by fun_prop
    exact ((d.continuousAt.log (Gamma_pos_of_pos h).ne').comp (f := fun y : ℝ => y+1) e).continuousWithinAt
  have ha := (hc.intervalIntegrable (μ := volume)).sub intervalIntegrable_log'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at ha ⊢
  apply ha.congr_fun _ measurableSet_Ioo
  intro x hx
  have h := hx.1
  change log (Gamma (x+1)) - log x = log (Gamma x)
  rw [Gamma_add_one h.ne', log_mul h.ne' (Gamma_pos_of_pos h).ne', add_sub_cancel_left]

lemma trigInt (c : ℝ) : IntervalIntegrable (fun x => log (sin (c*x))) volume 0 1 := by
  apply MeromorphicOn.intervalIntegrable_log
  exact (show AnalyticOnNhd ℝ (fun x : ℝ => sin (c*x)) [[(0:ℝ),1]] from fun x _ => analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)).meromorphicOn

lemma mirror (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, f (1-x)) = ∫ x in (0:ℝ)..1, f x := by
  rw [integral_comp_sub_left, sub_self, sub_zero]

lemma reduce :
    2 * (∫ x in (0:ℝ)..1, L x) = log π - ∫ x in (0:ℝ)..1, S x := by
  have hm : IntervalIntegrable (fun x => L (1-x)) volume 0 1 := by
    simpa using (intL.comp_sub_left 1).symm
  have hs : IntervalIntegrable S volume 0 1 := trigInt π
  rw [two_mul]
  conv_lhs => rhs; rw [← mirror L]
  rw [← integral_add intL hm]
  have e : (∫ x in (0:ℝ)..1, L x + L (1-x)) = ∫ x in (0:ℝ)..1, log π - S x := by
    rw [integral_of_le zero_le_one, integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have h := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
      (mul_lt_of_lt_one_right pi_pos hx.2)
    unfold L S
    rw [← log_mul (Gamma_pos_of_pos hx.1).ne' (Gamma_pos_of_pos (sub_pos.mpr hx.2)).ne',
      Gamma_mul_Gamma_one_sub, log_div pi_ne_zero h.ne']
  rw [e, integral_sub intervalIntegrable_const hs, intervalIntegral.integral_const, sub_zero, one_smul]

lemma sineMean : (∫ x in (0:ℝ)..1, S x) = -log 2 := by
  let H := fun x : ℝ => S (x/2)
  have ih : IntervalIntegrable H volume 0 1 := by
    simpa [H, S, div_mul_eq_mul_div, mul_div_assoc] using trigInt (π/2)
  have im : IntervalIntegrable (fun x => H (1-x)) volume 0 1 := by
    simpa using (ih.comp_sub_left 1).symm
  have split : (∫ x in (0:ℝ)..1, S x) =
      ∫ x in (0:ℝ)..1, log 2 + H x + H (1-x) := by
    rw [integral_of_le zero_le_one, integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have pos : ∀ y : ℝ, 0 < y → y < 1 → 0 < sin (π*(y/2)) := fun y hy hy' =>
      sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right pi_pos (by linarith))
    have p := pos x hx.1 hx.2
    have q := pos (1-x) (sub_pos.mpr hx.2) (by linarith [hx.1])
    unfold H S
    rw [← log_mul two_ne_zero p.ne', ← log_mul (by positivity) q.ne',
      show π*((1-x)/2) = π/2-π*(x/2) by ring, sin_pi_div_two_sub,
      ← sin_two_mul, show 2*(π*(x/2)) = π*x by ring]
  rw [integral_add (intervalIntegrable_const.add ih) im,
    integral_add intervalIntegrable_const ih, intervalIntegral.integral_const, sub_zero, one_smul,
    mirror H] at split
  have hs : IntervalIntegrable S volume 0 1 := trigInt π
  have symm : (∫ x in (1/2:ℝ)..1, S x) = ∫ x in (0:ℝ)..1/2, S x := by
    rw [← show (∫ x in (1/2:ℝ)..1, S (1-x)) = ∫ x in (0:ℝ)..1/2, S x by
      rw [integral_comp_sub_left, sub_self, show (1:ℝ)-1/2 = 1/2 by norm_num] ]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [S]
    rw [mul_sub, mul_one, sin_pi_sub]
  have add := integral_add_adjacent_intervals
    (hs.mono_set (show [[(0:ℝ),1/2]] ⊆ [[(0:ℝ),1]] by norm_num [uIcc]; grind))
    (hs.mono_set (show [[(1/2:ℝ),1]] ⊆ [[(0:ℝ),1]] by norm_num [uIcc]; grind))
  have scale : (∫ x in (0:ℝ)..1, H x) = 2 * ∫ x in (0:ℝ)..1/2, S x := by
    unfold H
    simp_rw [div_eq_mul_inv]
    rw [integral_comp_mul_right S (by norm_num), zero_mul, one_mul, inv_inv, smul_eq_mul]
  linarith

/-- x.ana.gamma.raabe.solution -/
theorem raabe : (∫ x in (0:ℝ)..1, log (Gamma x)) = 1/2 * log (2*π) := by
  have h := reduce
  rw [sineMean] at h
  rw [log_mul two_ne_zero pi_ne_zero]
  unfold L at h
  linarith
end Arche.Lessons.GammaFunction.Raabe
