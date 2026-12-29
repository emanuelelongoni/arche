import Mathlib

open Filter Topology Complex
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare2.Trig

def Mends (f : ℂ → ℂ) (v : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = v ∧ g =ᶠ[𝓝[≠] 0] f

lemma first : Mends (fun z => sin z / z) 1 := by
  refine ⟨dslope sin 0, analyticAt_sin.dslope _, ?_, ?_⟩
  · rw [dslope_same,(hasDerivAt_sin 0).deriv,cos_zero]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [dslope_of_ne _ (show z ≠ 0 from hz),slope_def_field,sin_zero,sub_zero,sub_zero]

lemma third : Mends (fun z => (1 - cos z) / z^2) (1/2) := by
  let g := dslope sin (0:ℂ)
  have ha : AnalyticAt ℂ g (0/2) := analyticAt_sin.dslope _
  refine ⟨fun z => (g (z/2))^2 / 2, ?_, ?_, ?_⟩
  · exact ((ha.comp (f := fun z : ℂ => z/2) (by fun_prop)).pow 2).div_const
  · simp [g,dslope_same,(hasDerivAt_sin 0).deriv]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    have hcos : cos z = 1 - 2 * sin (z/2)^2 := by
      have h0 := cos_two_mul_eq_one_sub (z/2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h0
      exact h0
    unfold g
    rw [dslope_of_ne _ (div_ne_zero hn two_ne_zero),slope_def_field,sin_zero,sub_zero,sub_zero,hcos]
    field_simp
    ring

lemma second (v : ℂ) : ¬ Mends (fun z => cos z / z) v := by
  rintro ⟨g,hg,_,he⟩
  have h : Tendsto (fun z => z * g z) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    simpa using! ((continuousAt_id.mul hg.continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have h' : Tendsto cos (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    apply h.congr'
    filter_upwards [he,self_mem_nhdsWithin] with z hz hn
    rw [hz,mul_div_cancel₀ _ (show z ≠ 0 from hn)]
  exact one_ne_zero (cos_zero.symm.trans (tendsto_nhds_unique
    (continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h'))

lemma grows : Tendsto (fun t : ℝ => Real.sinh t / t) atTop atTop := by
  have h : Tendsto (fun t : ℝ => Real.exp t / t) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  have k := Real.tendsto_exp_neg_atTop_nhds_zero.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  apply ((h.atTop_add k.neg).atTop_div_const (show (0:ℝ) < 2 by norm_num)).congr
  intro t
  rw [Real.sinh_eq]
  ring

lemma fourth (v : ℂ) : ¬ Mends (fun z => z * sin (1/z)) v := by
  rintro ⟨g,hg,_,he⟩
  let p (t : ℝ) : ℂ := 1 / (-(t:ℂ) * I)
  have pt : Tendsto p atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.neg.mul_const I⁻¹
      simpa [p,one_div,mul_inv,mul_comm] using h
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      show 1 / (-(t:ℂ) * I) ≠ 0
      exact div_ne_zero one_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ht.ne')) I_ne_zero)
  have l : Tendsto (fun t => (g (p t)).re) atTop (𝓝 (g 0).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hg.continuousAt.tendsto.comp
      (pt.mono_right nhdsWithin_le_nhds))
  have lim : Tendsto (fun t : ℝ => Real.sinh t / t) atTop (𝓝 (g 0).re) := by
    apply l.congr'
    filter_upwards [pt.eventually he] with t ht
    rw [ht]
    unfold p
    rw [one_div_one_div,sin_mul_I,sinh_neg,one_div,inv_mul_eq_div,neg_mul,neg_mul,neg_div_neg_eq,
      mul_div_mul_right _ _ I_ne_zero,← ofReal_sinh,← ofReal_div,ofReal_re]
  exact not_tendsto_nhds_of_tendsto_atTop grows _ lim

theorem which_can_be_mended :
    Mends (fun z => sin z / z) 1 ∧ (∀ v, ¬ Mends (fun z => cos z / z) v) ∧
    Mends (fun z => (1 - cos z) / z^2) (1/2) ∧ (∀ v, ¬ Mends (fun z => z * sin (1/z)) v) :=
  ⟨first,second,third,fourth⟩

set_option maxHeartbeats 600000 in
/-- A pole of order k is represented by meromorphic order -k. -/
theorem order_of_the_pole :
    meromorphicOrderAt (fun z : ℂ => sin z / z^3) 0 = ((-2:ℤ) : WithTop ℤ) ∧
    meromorphicOrderAt (fun z : ℂ => 1 / (exp z - 1)) 0 = ((-1:ℤ) : WithTop ℤ) ∧
    meromorphicOrderAt (fun z : ℂ => (1 - cos z) / z^5) 0 = ((-3:ℤ) : WithTop ℤ) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨g,hg,h0,he⟩ := first
    have hm : MeromorphicAt (fun z : ℂ => sin z / z^3) 0 :=
      analyticAt_sin.meromorphicAt.div ((analyticAt_id.pow 3).meromorphicAt)
    refine (meromorphicOrderAt_eq_int_iff hm).mpr ⟨g,hg,h0 ▸ one_ne_zero,?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with z hz hn
    have h : z ≠ 0 := hn
    rw [hz,sub_zero,smul_eq_mul,zpow_neg]
    norm_num
    field_simp
  · let g := dslope exp (0:ℂ)
    have hg : AnalyticAt ℂ g 0 := analyticAt_cexp.dslope _
    have h0 : g 0 = 1 := by rw [show g = dslope exp 0 from rfl,dslope_same,
      (hasDerivAt_exp 0).deriv,exp_zero]
    have hm : MeromorphicAt (fun z : ℂ => 1 / (exp z - 1)) 0 :=
      (show AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 from analyticAt_const).meromorphicAt.div
        (show AnalyticAt ℂ (fun z : ℂ => exp z - 1) 0 by fun_prop).meromorphicAt
    refine (meromorphicOrderAt_eq_int_iff hm).mpr ⟨g⁻¹,hg.inv (by simp [h0]),by simp [h0],?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h : z ≠ 0 := hz
    unfold g
    rw [Pi.inv_apply,dslope_of_ne _ h,slope_def_field,exp_zero,sub_zero,smul_eq_mul,zpow_neg,
      zpow_one,inv_div,inv_mul_eq_div,div_right_comm,div_self h]
  · obtain ⟨g,hg,h0,he⟩ := third
    have hm : MeromorphicAt (fun z : ℂ => (1 - cos z) / z^5) 0 :=
      (show AnalyticAt ℂ (fun z : ℂ => 1 - cos z) 0 by fun_prop).meromorphicAt.div
        ((analyticAt_id.pow 5).meromorphicAt)
    refine (meromorphicOrderAt_eq_int_iff hm).mpr ⟨g,hg,by rw [h0]; norm_num,?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with z hz hn
    have h : z ≠ 0 := hn
    rw [hz,sub_zero,smul_eq_mul,zpow_neg]
    norm_num
    field_simp

end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare2.Trig
