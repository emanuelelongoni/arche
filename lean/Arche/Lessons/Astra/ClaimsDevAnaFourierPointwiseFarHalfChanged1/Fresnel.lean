import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Fresnel

open Complex MeasureTheory Set
open scoped Real
noncomputable section
def wave (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)^2)
def K : ℂ := 4 * π * I
def tail (x : ℝ) := wave x / (x:ℂ)^2
lemma cw : Continuous wave := by unfold wave; fun_prop
lemma nw (x) : ‖wave x‖ = 1 := by
  rw [wave,norm_exp, ← ofReal_pow]
  simp [sq]
lemma d (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => wave y / y) (K * wave x - tail x) x := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have dw := (((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).const_mul (2*π*I)).cexp
  convert dw.div (Complex.ofRealCLM.hasDerivAt (x := x)) hn using 1
  · rfl
  simp [wave, K, tail]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma converges : ∃ C : ℂ, Tendsto (fun p : ℝ × ℝ => ∫ x in -p.1..p.2, wave x) atTop (𝓝 C) := by
  have it : IntegrableOn tail (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) one_pos).mono'
    · exact (cw.measurable.div (continuous_ofReal.pow 2).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0 < x := zero_lt_one.trans hx
    simp [tail,nw,Real.norm_eq_abs, abs_of_pos xp,Real.rpow_neg xp.le]
  have ct : ContinuousOn tail (Ici 1) := by
    unfold tail
    exact cw.continuousOn.div (continuous_ofReal.pow 2).continuousOn (fun x hx => pow_ne_zero _ (ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'))
  have eq (x : ℝ) (hx : 1 ≤ x) :
      (∫ t in (0:ℝ)..x, wave t) = (∫ t in (0:ℝ)..1, wave t) +
      ((wave x / x - wave 1 / (1:ℂ)) + ∫ t in (1:ℝ)..x, tail t) / K := by
    have c := ct.mono (show Icc 1 x ⊆ Ici (1:ℝ) from fun _ ht => ht.1)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (f := fun t : ℝ => wave t / t) (f' := fun t => K * wave t - tail t)
      (cw.continuousOn.div continuous_ofReal.continuousOn fun t ht =>
        ofReal_ne_zero.mpr (zero_lt_one.trans_le ht.1).ne')
      (fun t ht => d t (zero_lt_one.trans ht.1).ne')
      (((continuous_const.mul cw).continuousOn.sub c).intervalIntegrable_of_Icc hx)
    rw [intervalIntegral.integral_sub (f := fun y => K * wave y) ((continuous_const.mul cw).intervalIntegrable _ _)
      (c.intervalIntegrable_of_Icc hx), intervalIntegral.integral_const_mul, ofReal_one] at h
    have kn : K ≠ 0 := by unfold K; simp [Real.pi_ne_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (cw.intervalIntegrable 0 1)
      (cw.intervalIntegrable 1 x), ← h, sub_add_cancel, mul_div_cancel_left₀ _ kn]
  have z : Tendsto (fun x : ℝ => wave x / x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [nw, Real.norm_eq_abs,abs_of_pos hx]
  have l := tendsto_const_nhds (x := ∫ t in (0:ℝ)..1, wave t) |>.add
    (((z.sub_const (wave 1 / (1:ℂ))).add
      (intervalIntegral_tendsto_integral_Ioi 1 it tendsto_id)).div_const K)
  have l' := l.congr' (show ∀ᶠ x in atTop, _ = ∫ t in (0:ℝ)..x, wave t from
    (eventually_ge_atTop 1).mono fun x hx => (eq x hx).symm)
  have fst : Tendsto Prod.fst (atTop : Filter (ℝ × ℝ)) atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have snd : Tendsto Prod.snd (atTop : Filter (ℝ × ℝ)) atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  refine ⟨_, ((l'.comp fst).add (l'.comp snd)).congr ?_⟩
  intro p
  simp only [Function.comp_apply]
  rw [← intervalIntegral.integral_add_adjacent_intervals (cw.intervalIntegrable (-p.1) 0)
    (cw.intervalIntegrable 0 p.2)]
  have a := intervalIntegral.integral_comp_neg wave (a := 0) (b := p.1)
  simpa [wave] using congrArg (fun v => v + ∫ t in (0:ℝ)..p.2, wave t) a
end

end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Fresnel
