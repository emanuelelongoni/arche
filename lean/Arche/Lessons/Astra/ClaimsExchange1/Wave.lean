import Arche.Lessons.Astra.ClaimsExchange1.Slices

namespace Arche.Lessons.Astra.ClaimsExchange1.Wave
open Filter Topology Set MeasureTheory Real
noncomputable section

def kernel (x y : ℝ) := exp (-x*y) * sin x
def primitive (y x : ℝ) := (1 - exp (-y*x) * (cos x + y * sin x)) / (1 + y^2)
def tail (R y : ℝ) := exp (-R*y) * ((cos R + y * sin R) / (1 + y^2))

lemma deriv_kernel (x y : ℝ) : HasDerivAt (primitive y) (kernel x y) x := by
  have d := ((((hasDerivAt_id' x).const_mul (-y)).exp.mul
    ((hasDerivAt_cos x).add ((hasDerivAt_sin x).const_mul y))).const_sub 1).div_const (1+y^2)
  convert d using 1
  · rfl
  · unfold kernel
    simp only [Pi.add_apply]
    rw [show -x*y = -y*x by ring]
    field_simp
    ring

lemma vertical (B x : ℝ) :
    (∫ y in (0:ℝ)..B, kernel x y) = sinc x - exp (-B*x) * sinc x := by
  by_cases hx : x = 0
  · simp [hx,kernel]
  unfold kernel
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hx),integral_exp,mul_zero,
    exp_zero,smul_eq_mul,sinc_of_ne_zero hx,show -x*B = -B*x by ring]
  field_simp
  ring

lemma horizontal (R y : ℝ) :
    (∫ x in (0:ℝ)..R, kernel x y) = 1 / (1+y^2) - tail R y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_kernel x y)
    ((show Continuous (fun x => kernel x y) by unfold kernel; fun_prop).intervalIntegrable _ _)]
  simp [primitive,tail]
  ring

lemma tail_cont (R : ℝ) : Continuous (tail R) := by
  unfold tail
  fun_prop (disch := intro y; positivity)

lemma identity {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    (∫ x in (0:ℝ)..R, sinc x) - (∫ x in (0:ℝ)..R, exp (-B*x) * sinc x) =
      arctan B - ∫ y in (0:ℝ)..B, tail R y := by
  have e := (Slices.certificate kernel 0 R 0 B hR.le hB.le
    (show Continuous (Function.uncurry kernel) by unfold Function.uncurry kernel; fun_prop).continuousOn).2
  simp_rw [vertical,horizontal] at e
  have ce : Continuous (fun x => exp (-B*x) * sinc x) := by fun_prop
  have cr : Continuous (fun y : ℝ => 1 / (1+y^2)) := by fun_prop (disch := intro y; positivity)
  rw [intervalIntegral.integral_sub (continuous_sinc.intervalIntegrable _ _)
      (ce.intervalIntegrable _ _),
    intervalIntegral.integral_sub (cr.intervalIntegrable _ _) ((tail_cont R).intervalIntegrable _ _),
    integral_one_div_one_add_sq, arctan_zero, sub_zero] at e
  exact e

lemma cap {g : ℝ → ℝ} (cg : Continuous g) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hg : ∀ x, |g x| ≤ exp (-a*x)) :
    |∫ x in (0:ℝ)..b, g x| ≤ a⁻¹ := by
  refine (intervalIntegral.abs_integral_le_integral_abs hb).trans ?_
  have ce : Continuous (fun x => exp (-a*x)) := by fun_prop
  apply (intervalIntegral.integral_mono hb (cg.abs.intervalIntegrable _ _)
    (ce.intervalIntegrable _ _) hg).trans
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr ha.ne'),
    integral_exp, mul_zero,exp_zero,smul_eq_mul,inv_neg]
  nlinarith [mul_nonneg (inv_nonneg.mpr ha.le) (exp_pos (-a*b)).le]

lemma close {R B : ℝ} (hR : 0 < R) (hB : 0 < B) :
    |(∫ x in (0:ℝ)..R, sinc x) - arctan B| ≤ B⁻¹ + R⁻¹ := by
  have e := identity hR hB
  have a : |∫ x in (0:ℝ)..R, exp (-B*x) * sinc x| ≤ B⁻¹ := by
    apply cap (by fun_prop) hB hR.le
    intro x
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sinc_le_one x)
  have b : |∫ y in (0:ℝ)..B, tail R y| ≤ R⁻¹ := by
    apply cap (tail_cont R) hR hB.le
    intro y
    rw [tail, abs_mul, abs_of_pos (exp_pos _), abs_div,
      abs_of_pos (show 0 < 1+y^2 by positivity)]
    apply mul_le_of_le_one_right (exp_pos _).le
    rw [div_le_one (by positivity : 0 < 1+y^2)]
    have h : (cos R + y*sin R)^2 ≤ 1+y^2 := by
      nlinarith [sq_nonneg (sin R - y*cos R),sin_sq_add_cos_sq R,
        congrArg (fun t : ℝ => y^2 * t) (sin_sq_add_cos_sq R)]
    nlinarith [sq_abs (cos R + y*sin R),sq_nonneg y,sq_nonneg (y^2)]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).2],
    by linarith [(abs_le.mp a).2,(abs_le.mp b).1]⟩

/-- Letting B increase first retains the sharper bound from the text. -/
lemma error (R : ℝ) (hR : 0 < R) :
    |(∫ x in (0:ℝ)..R, sin x / x) - π/2| ≤ R⁻¹ := by
  have eq : (∫ x in (0:ℝ)..R, sin x / x) = ∫ x in (0:ℝ)..R, sinc x := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hR.le]
    exact Eventually.of_forall fun x hx => (sinc_of_ne_zero hx.1.ne').symm
  rw [eq]
  have ha : Tendsto arctan atTop (𝓝 (π/2)) :=
    tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun B : ℝ => B⁻¹ + R⁻¹) atTop (𝓝 (0 + R⁻¹)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  rw [zero_add] at hb
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub ha).abs) hb
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB using close hR hB

theorem certificate :
    Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, sin x / x) atTop (𝓝 (π/2)) ∧
    ∀ R : ℝ, 0 < R → |(∫ x in (0:ℝ)..R, sin x / x) - π/2| ≤ 1/R := by
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_,by simpa only [one_div] using error⟩
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [Real.dist_eq]
  exact error R hR

end
end Arche.Lessons.Astra.ClaimsExchange1.Wave
