import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Arc
noncomputable section
open Set Filter Topology MeasureTheory Complex Real Metric

def arc (f : ℂ → ℂ) (R : ℝ) := ∫ t in (0:ℝ)..π,
  deriv (circleMap 0 R) t * f (circleMap 0 R t)

def rat (f : ℂ → ℂ) (z : ℂ) := f z / (1 + z^2)

lemma poles (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R : ℝ) (h : 1 < R) :
    circleIntegral (rat f) 0 R = π * (f I - f (-I)) := by
  let g := fun z => f z / (2*I)
  have dg : DifferentiableOn ℂ g (closedBall 0 R) := (hf.div_const _).differentiableOn
  have hi : I ∈ ball (0:ℂ) R := by simpa using h
  have hj : -I ∈ ball (0:ℂ) R := by simpa using h
  have hp : 0 < R := by linarith
  have ni : I ∉ sphere (0:ℂ) R := by simpa using h.ne
  have nj : -I ∉ sphere (0:ℂ) R := by simpa using h.ne
  have ci (w : ℂ) (hw : w ∉ sphere (0:ℂ) R) :
      CircleIntegrable (fun z => (z-w)⁻¹ • g z) 0 R := by
    apply ContinuousOn.circleIntegrable hp.le
    exact ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
      sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw)).smul
        (dg.continuousOn.mono sphere_subset_closedBall)
  rw [circleIntegral.integral_congr hp.le (g := fun z =>
    (z-I)⁻¹ • g z - (z- -I)⁻¹ • g z) ?_, circleIntegral.integral_sub (ci _ ni) (ci _ nj),
    dg.circleIntegral_sub_inv_smul hi, dg.circleIntegral_sub_inv_smul hj]
  · simp only [smul_eq_mul,g]
    field_simp
  · intro z hz
    have a := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ni)
    have b := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz nj)
    have e : 1 + z^2 = (z-I)*(z- -I) := by
      rw [sub_neg_eq_add, mul_comm, ← sq_sub_sq, I_sq]; ring
    simp only [rat, e, smul_eq_mul, g]
    field_simp
    ring

lemma splitCircle (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R : ℝ) (h : 1 < R) :
    arc (rat f) R - arc (fun z => rat f (-z)) R = π * (f I - f (-I)) := by
  let u := fun t => deriv (circleMap 0 R) t * rat f (circleMap 0 R t)
  have cu : Continuous u := by
    simp only [u, deriv_circleMap, rat]
    apply Continuous.mul (by fun_prop)
    apply Continuous.div (hf.continuous.comp (by fun_prop)) (by fun_prop)
    intro t he
    have eq := congrArg norm (show circleMap 0 R t ^ 2 = -1 by linear_combination he)
    rw [norm_pow, norm_circleMap_zero, sq_abs, norm_neg, norm_one] at eq
    nlinarith
  have shift (t : ℝ) : circleMap 0 R (t+π) = -circleMap 0 R t := by
    simp [circleMap, add_mul, Complex.exp_add]
  rw [← poles f hf R h]
  change _ = ∫ t in (0:ℝ)..2*π, u t
  rw [two_mul, ← intervalIntegral.integral_add_adjacent_intervals
    (cu.intervalIntegrable 0 π) (cu.intervalIntegrable π (π+π))]
  have e := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := π) u π
  rw [zero_add] at e
  rw [← e, sub_eq_add_neg]
  congr 1
  unfold arc
  rw [← intervalIntegral.integral_neg]
  simp only [u, deriv_circleMap, shift, neg_mul]

def first (z : ℂ) := z^2 / (1 + z^4)
def up := rat (fun z => Complex.exp (I*z))
def down := rat (fun z => Complex.exp (-I*z))

lemma decay (f : ℂ → ℂ) (h : ∀ z : ℂ, 2 ≤ ‖z‖ → 0 ≤ z.im → ‖f z‖ ≤ 2 / ‖z‖^2) :
    Tendsto (arc f) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun R : ℝ => (2/R)*π)
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    have hr : 0 < R := by linarith
    rw [arc]
    conv_rhs => rw [← abs_of_pos Real.pi_pos, ← sub_zero π]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le Real.pi_pos.le] at ht
    have hn : ‖circleMap 0 R t‖ = R := by rw [norm_circleMap_zero, abs_of_pos hr]
    have hu := h (circleMap 0 R t) (hn.symm ▸ hR) (by
      rw [circleMap_zero_im]
      exact mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩))
    rw [hn] at hu
    rw [deriv_circleMap,norm_mul,norm_mul,hn,norm_I,mul_one]
    exact (mul_le_mul_of_nonneg_left hu hr.le).trans_eq (by field_simp)
  · simpa using (tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id |>.mul_const π

lemma decayFirst : Tendsto (arc first) atTop (𝓝 0) := by
  apply decay
  intro z hz _
  have b : ‖z‖^4 - 1 ≤ ‖1+z^4‖ := by
    have t := norm_add_le (1 + z^4) (-1:ℂ)
    rw [show (1+z^4)+ -1 = z^4 by ring, norm_pow, norm_neg, norm_one] at t
    linarith
  have p : 2 ≤ ‖z‖^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hz 4]
  rw [first,norm_div,norm_pow,div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith

lemma decayUp : Tendsto (arc up) atTop (𝓝 0) := by
  apply decay
  intro z hz him
  have b : ‖z‖^2 - 1 ≤ ‖1+z^2‖ := by
    have t := norm_add_le (1 + z^2) (-1:ℂ)
    rw [show (1+z^2)+ -1 = z^2 by ring, norm_pow, norm_neg, norm_one] at t
    linarith
  have he : ‖Complex.exp (I*z)‖ ≤ 1 := by
    simpa [Complex.norm_exp] using him
  rw [up,rat,norm_div,div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖z‖)]

lemma second (R : ℝ) (h : 1 < R) : arc (rat id) R = π * I := by
  have he := splitCircle id differentiable_id R h
  have eq : (fun z => rat id (-z)) = fun z => -rat id z := by ext; simp [rat, neg_div]
  rw [eq] at he
  simp only [arc, mul_neg, intervalIntegral.integral_neg, id_eq] at he ⊢
  linear_combination he / 2

lemma last : Tendsto (arc down) atTop (𝓝 (π * (Complex.exp 1 - Complex.exp (-1)))) := by
  have e : (arc down) =ᶠ[atTop] fun R => π * (Complex.exp 1 - Complex.exp (-1)) + arc up R := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
    apply sub_eq_iff_eq_add.mp
    simpa [down,up,rat, I_mul_I] using!
      splitCircle (fun z => Complex.exp (-I*z)) (by fun_prop) R hR
  exact (by simpa using (tendsto_const_nhds (x := π * (Complex.exp 1 - Complex.exp (-1)))).add decayUp :
    Tendsto (fun R => π * (Complex.exp 1 - Complex.exp (-1)) + arc up R) atTop _).congr' e.symm

theorem free_way_back :
    Tendsto (arc first) atTop (𝓝 0) ∧
    ¬ Tendsto (arc (rat id)) atTop (𝓝 0) ∧
    Tendsto (arc up) atTop (𝓝 0) ∧
    ¬ Tendsto (arc down) atTop (𝓝 0) := by
  refine ⟨decayFirst, ?_, decayUp, ?_⟩
  · intro h
    have t : Tendsto (arc (rat id)) atTop (𝓝 (π*I)) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop (1:ℝ)).mono fun R hr => (second R hr).symm)
    simpa [Real.pi_ne_zero] using tendsto_nhds_unique t h
  · intro h
    have e : Complex.exp 1 ≠ Complex.exp (-1) := by
      intro eq
      have hn := congrArg norm eq
      norm_num [Complex.norm_exp] at hn
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr e))
      (tendsto_nhds_unique last h)

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexResiduePathsBesideTheLine2.Arc
