import Arche.Lessons.Astra.ClaimsToAlgebra1.Tap
namespace Arche.Lessons.Astra.ClaimsToAlgebra1.Swing
open MeasureTheory Set Real Filter Topology
noncomputable section

open Tap

theorem certificate (c : ℝ) (hc : 0 < c) (cl : c < 1) :
    let ω := √(1-c^2)
    let q := exp (-c*π/ω)
    (∫ t in Ioi (0:ℝ), 1/ω * exp (-c*t) * |sin (ω*t)|) = (1+q)/(1-q) := by
  intro ω q
  let L := π/ω
  let f := fun t => 1/ω * exp (-c*t) * |sin (ω*t)|
  have hp : 0 < ω := sqrt_pos.mpr (by nlinarith)
  have hL : 0 < L := by unfold L; positivity
  have e : ω*L = π := mul_div_cancel₀ _ hp.ne'
  have hq : q < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) pi_pos) hp)
  have cont : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul (1/ω)).mono'
      cont.aestronglyMeasurable ?_
    filter_upwards with t
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have step (t : ℝ) : f (t+L) = q*f t := by
    have eq := Tap.certificate c hc.le cl (t+L)
    change k c ω (t+L) + q*k c ω (t+L-L) = 0 at eq
    rw [add_sub_cancel_right] at eq
    have af (s : ℝ) : f s = |k c ω s| := by
      unfold k f
      rw [abs_mul,abs_of_pos (show 0 < 1/ω * exp (-c*s) by positivity)]
    rw [af,af,eq_neg_of_add_eq_zero_left eq,abs_neg,abs_mul,abs_of_pos (show 0 < q from exp_pos _)]
  have tail : (∫ t in Ioi L, f t) = q * ∫ t in Ioi (0:ℝ), f t := by
    have hl : Tendsto (fun x : ℝ => x+L) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hL.le) tendsto_id
    apply tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi L
      (hi.mono_set (Ioi_subset_Ioi hL.le)) hl)
    refine ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul q).congr ?_
    intro x
    simpa only [id_eq,zero_add,step,intervalIntegral.integral_const_mul] using
      (intervalIntegral.integral_comp_add_right f (a := 0) (b := x) L)
  let F := fun t => -exp (-c*t) * (cos (ω*t) + c/ω * sin (ω*t))
  have hd (t : ℝ) (ht : t ∈ uIcc 0 L) : HasDerivAt F (f t) t := by
    rw [uIcc_of_le hL.le] at ht
    have a := (hasDerivAt_id' t).const_mul ω
    have b := (hasDerivAt_id' t).const_mul (-c)
    have ds := b.exp.neg.mul (a.cos.add (a.sin.const_mul (c/ω)))
    convert ds using 1
    unfold f
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp.le ht.1)
      ((mul_le_mul_of_nonneg_left ht.2 hp.le).trans_eq e))]
    have hω : ω^2 = 1-c^2 := sq_sqrt (by nlinarith)
    simp only [Pi.add_apply, Pi.neg_apply, mul_one]
    field_simp
    linear_combination -exp (-c*t)*sin (ω*t)*hω
  have h := intervalIntegral.integral_Ioi_sub_Ioi hi hL.le
  rw [tail,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cont.intervalIntegrable _ _)] at h
  have last : F L - F 0 = 1+q := by
    unfold F
    rw [e,show -c*L = -c*π/ω by unfold L;ring]
    simp [q,add_comm]
  rw [last] at h
  exact (eq_div_iff (sub_pos.mpr hq).ne').mpr (by change (∫ t in Ioi (0:ℝ), f t)*(1-q) = _; linarith)

end
end Arche.Lessons.Astra.ClaimsToAlgebra1.Swing
