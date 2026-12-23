import Mathlib

open MeasureTheory Set Real Filter Topology intervalIntegral
noncomputable section
namespace Arche.Lessons.RiemannIntegral.GaussianParameter

private def bell (x : ℝ) := exp (-(x^2))
private lemma cont : Continuous bell := by unfold bell; fun_prop

private def H (x : ℝ) := ∫ t in (0:ℝ)..x, bell t

private lemma evenArea (x : ℝ) : (∫ t in -x..x, bell t) = 2 * H x := by
  have e := integral_comp_neg (a := 0) (b := x) bell
  simp [bell] at e
  rw [← integral_add_adjacent_intervals (cont.intervalIntegrable (-x) 0)
    (cont.intervalIntegrable 0 x)]
  unfold H bell
  rw [← e, two_mul]

private def g (x t : ℝ) := exp (-(x^2)*(1+t^2)) / (1+t^2)
private def d (x t : ℝ) := -2*x*exp (-(x^2)*(1+t^2))
private lemma cg (x : ℝ) : Continuous (g x) := by
  unfold g
  fun_prop (disch := intro t; positivity)

private lemma partialD (x t : ℝ) : HasDerivAt (fun y => g y t) (d x t) x := by
  unfold g d
  convert ((((hasDerivAt_id' x).pow 2).neg.mul_const (1+t^2)).exp.div_const (1+t^2)) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

private def B (x : ℝ) := ∫ t in (0:ℝ)..1, g x t

set_option maxHeartbeats 650000 in
private lemma diffB (x : ℝ) : HasDerivAt B
    (-2*x*bell x * ∫ t in (0:ℝ)..1, exp (-(x^2)*t^2)) x := by
  have cd : Continuous (d x) := by unfold d; fun_prop
  have h : HasDerivAt B (∫ t in (0:ℝ)..1, d x t) x := by
    let D (y t : ℝ) := -2 * exp (-(y^2)*(1+t^2)) +
      (-2*y) * (exp (-(y^2)*(1+t^2)) * (-2*y*(1+t^2)))
    have second (y t : ℝ) : HasDerivAt (fun z => d z t) (D y t) y := by
      unfold d D
      convert ((hasDerivAt_id' y).const_mul (-2)).mul
        (((hasDerivAt_id' y).pow 2).neg.mul_const (1+t^2)).exp using 1
      simp only [Pi.neg_apply, Pi.pow_apply]
      ring
    obtain ⟨K,hK⟩ := ((isCompact_closedBall x 1).prod
      (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := fun p => D p.1 p.2) (Continuous.continuousOn (by unfold D; fun_prop))
    have kp : 0 ≤ K := (norm_nonneg _).trans (hK (x,0)
      ⟨Metric.mem_closedBall_self zero_le_one, le_rfl, zero_le_one⟩)
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
    have z : Tendsto (fun h : ℝ => K*‖h‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[≠] (0:ℝ) ≤ 𝓝 0)).norm.const_mul K)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with h hn hs
    have ne : h ≠ 0 := hn
    have small : ‖h‖ ≤ 1 := by simpa using
      (Metric.mem_ball.mp hs).le
    simp only [smul_eq_mul, ← div_eq_inv_mul,B]
    rw [← intervalIntegral.integral_sub ((cg _).intervalIntegrable _ _)
      ((cg _).intervalIntegrable _ _), ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub (f := fun t => (g (x+h) t - g x t)/h) (Continuous.intervalIntegrable
        (((cg (x+h)).sub (cg x)).div_const h) _ _) (cd.intervalIntegrable _ _)]
    suffices bound : ∀ t ∈ uIoc (0:ℝ) 1, ‖(g (x+h) t - g x t)/h - d x t‖ ≤ K*‖h‖ by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => (g (x+h) t - g x t)/h - d x t) bound
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have lip (y : ℝ) (hy : y ∈ Metric.closedBall x ‖h‖) :
        ‖d y t - d x t‖ ≤ K*‖h‖ := by
      have hy' := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at hy'
      exact ((convex_closedBall x 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => d z t) (f' := fun z => D z t)
        (fun z _ => (second z t).hasDerivWithinAt)
        (fun z hz => hK (z,t) ⟨hz,ht.1.le,ht.2⟩) (Metric.mem_closedBall_self zero_le_one)
        (Metric.closedBall_subset_closedBall small hy)).trans (mul_le_mul_of_nonneg_left hy' kp)
    have rem := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => g y t - y*d x t) (f' := fun y => d y t - d x t)
      (fun y _ => by
        simpa using! ((partialD y t).sub ((hasDerivAt_id' y).mul_const (d x t))).hasDerivWithinAt)
      lip (Metric.mem_closedBall_self (norm_nonneg h))
      (show x+h ∈ Metric.closedBall x ‖h‖ by simp [Metric.mem_closedBall,dist_eq_norm])
    rw [add_sub_cancel_left] at rem
    rw [show (g (x+h) t - g x t)/h - d x t =
      ((g (x+h) t - (x+h)*d x t) - (g x t - x*d x t))/h by field_simp; ring,
      norm_div, div_le_iff₀ (norm_pos_iff.mpr ne)]
    exact rem
  have eq : d x = fun t => -2*x*bell x * exp (-(x^2)*t^2) := by
    ext t
    unfold d bell
    rw [mul_assoc (-2*x), ← exp_add]
    ring_nf
  rw [eq, intervalIntegral.integral_const_mul] at h
  exact h

private lemma cancel (x : ℝ) : HasDerivAt (fun y => H y ^ 2 + B y) 0 x := by
  have a : HasDerivAt H (bell x) x := integral_hasDerivAt_right
    (cont.intervalIntegrable 0 x) (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
  have sub : x * (∫ t in (0:ℝ)..1, exp (-(x^2)*t^2)) = H x := by
    by_cases hx : x = 0
    · simp [hx,H]
    have e := integral_comp_mul_left (a := 0) (b := 1) bell hx
    simp [bell, mul_pow] at e
    unfold H bell
    simp only [neg_mul]
    rw [e, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  convert (a.pow 2).add (diffB x) using 1
  linear_combination 2 * bell x * sub

private lemma total (x : ℝ) : H x ^ 2 + B x = π/4 := by
  rw [is_const_of_deriv_eq_zero (f := fun y => H y ^ 2 + B y)
    (fun y => (cancel y).differentiableAt) (fun y => (cancel y).deriv) x 0]
  simp only [H,B,g,integral_same,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_mul,exp_zero,
    zero_add]
  rw [integral_one_div_one_add_sq, arctan_one, arctan_zero, sub_zero]

/-- ana.integral.gaussian.proof-by-a-parameter -/
theorem gaussian : Tendsto (fun x : ℝ => ∫ t in -x..x, exp (-(t^2))) atTop (𝓝 (√π)) := by
  have small : Tendsto B atTop (𝓝 0) := by
    have decay : Tendsto bell atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds decay
      (fun x => intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by unfold g; positivity)) ?_
    intro x
    have h := integral_mono_on (by norm_num : (0:ℝ) ≤ 1) ((cg x).intervalIntegrable 0 1
      (μ := volume)) (intervalIntegrable_const (c := bell x)) (fun t _ => by
        unfold g bell
        exact (div_le_self (exp_pos _).le (by nlinarith)).trans
          (exp_le_exp.mpr (by nlinarith [sq_nonneg (x*t)])))
    simpa [B] using h
  have lim : Tendsto (fun x => H x ^ 2) atTop (𝓝 (π/4)) := by
    simpa only [sub_zero,show (fun x => π/4 - B x) = (fun x => H x ^ 2) from
      funext fun x => by linarith [total x]] using (tendsto_const_nhds (x := π/4)).sub small
  have l := lim.sqrt.const_mul 2
  rw [sqrt_div pi_pos.le, show √(4:ℝ) = 2 by norm_num, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have hp : 0 ≤ H x := intervalIntegral.integral_nonneg hx (fun t _ => (exp_pos _).le)
  rw [sqrt_sq hp]
  exact (evenArea x).symm

end Arche.Lessons.RiemannIntegral.GaussianParameter
