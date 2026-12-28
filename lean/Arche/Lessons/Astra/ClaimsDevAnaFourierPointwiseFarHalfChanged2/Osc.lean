import Arche.Lessons.FourierSeries.RiemannLebesgue

open MeasureTheory Filter Topology Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Osc
open FourierSeries.RiemannLebesgue

lemma fast (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, f x * cos (t*x)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, f x * sin (t*x)) atTop (𝓝 0) := by
  have grow : Tendsto (fun t : ℝ => t/(2*π)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have up : Tendsto (fun t : ℝ => t/(2*π)) atTop far :=
    tendsto_comap_iff.mpr (tendsto_abs_atTop_atTop.comp grow)
  have h := (steps (f := fun x => (f x : ℂ)) zero_lt_one (by fun_prop)).comp up
  have e (t : ℝ) (x : ℝ) : wave (t/(2*π)) x = Complex.exp ((↑(t*x) : ℂ)*Complex.I) := by
    unfold wave
    congr 1
    push_cast
    field_simp
  have hi (t : ℝ) : IntegrableOn (fun x => (f x : ℂ)*wave (t/(2*π)) x)
      (Set.Ioc (0:ℝ) 1) := by
    apply Continuous.integrableOn_Ioc
    unfold wave
    fun_prop
  constructor
  · have h' := (Complex.continuous_re.tendsto 0).comp h
    rw [Complex.zero_re] at h'
    apply h'.congr
    intro t
    simp only [Function.comp_apply,J,intervalIntegral.integral_of_le zero_le_one]
    rw [← RCLike.re_to_complex,← integral_re (hi t)]
    simp [e,-Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]
  · have h' := (Complex.continuous_im.tendsto 0).comp h
    rw [Complex.zero_im] at h'
    apply h'.congr
    intro t
    simp only [Function.comp_apply,J,intervalIntegral.integral_of_le zero_le_one]
    rw [← RCLike.im_to_complex,← integral_im (hi t)]
    simp [e,-Complex.ofReal_mul,Complex.exp_ofReal_mul_I_im]

lemma weighted :
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, exp x * sin (t*x)^2) atTop (𝓝 ((exp 1-1)/2)) := by
  have grow : Tendsto (fun t : ℝ => 2*t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h := ((fast exp continuous_exp).1.comp grow).div_const 2
  have l := tendsto_const_nhds (x := (exp 1-1)/2) |>.sub h
  rw [zero_div,sub_zero] at l
  apply l.congr
  intro t
  simp only [Function.comp_apply]
  have e : exp 1 - 1 = ∫ x in (0:ℝ)..1, exp x := by simp [integral_exp]
  rw [e,← intervalIntegral.integral_div,← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [sin_sq_eq_half_sub,mul_assoc 2 t x]
  ring

lemma mixed :
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, x^2 * sin (t*x) * cos (t*x)) atTop (𝓝 0) := by
  have grow : Tendsto (fun t : ℝ => 2*t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h := ((fast (fun x => x^2) (by fun_prop)).2.comp grow).div_const 2
  rw [zero_div] at h
  apply h.congr
  intro t
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [mul_assoc 2 t x,sin_two_mul]
  ring

lemma absolute :
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, |sin (t*x)|) atTop (𝓝 (2/π)) := by
  let g (x : ℝ) := |sin x| - 2/π
  have per : Function.Periodic g π := fun x => by simp [g,sin_add_pi]
  have hi : IntervalIntegrable g volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold g
    fun_prop
  have zero : (∫ x in (0:ℝ)..π, g x) = 0 := by
    unfold g
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const]
    have eq : (∫ x in (0:ℝ)..π, |sin x|) = ∫ x in (0:ℝ)..π, sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le pi_pos.le] at hx
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
    rw [eq,integral_sin,intervalIntegral.integral_const]
    simp
    field_simp
    ring
  let A := (fun t => ∫ x in (0:ℝ)..t, g x) '' Set.Icc 0 π
  have lim : Tendsto (fun t : ℝ => (∫ x in (0:ℝ)..t, g x)/t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => sInf A / t) atTop (𝓝 0))
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => sSup A / t) atTop (𝓝 0)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      apply div_le_div_of_nonneg_right _ ht.le
      simpa [zero,A] using per.sInf_add_zsmul_le_integral_of_pos hi pi_pos t
    · filter_upwards [eventually_gt_atTop 0] with t ht
      apply div_le_div_of_nonneg_right _ ht.le
      simpa [zero,A] using per.integral_le_sSup_add_zsmul_of_pos hi pi_pos t
  have h := lim.add_const (2/π)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold g
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const,intervalIntegral.integral_const,
      intervalIntegral.integral_comp_mul_left (fun x => |sin x|) ht.ne']
  simp only [smul_eq_mul,sub_zero,mul_zero,mul_one]
  field_simp
  ring

theorem which_tend_to_zero :
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, x^2*cos (t*x)) atTop (𝓝 0) ∧
    (Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, exp x * sin (t*x)^2) atTop (𝓝 ((exp 1-1)/2)) ∧
      0 < (exp 1-1)/2) ∧
    Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, x^2 * sin (t*x) * cos (t*x)) atTop (𝓝 0) ∧
    (Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, |sin (t*x)|) atTop (𝓝 (2/π)) ∧ 0 < 2/π) :=
  ⟨(fast _ (by fun_prop)).1,⟨weighted,by linarith [Real.add_one_le_exp (1:ℝ)]⟩,mixed,
    absolute,by positivity⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Osc
