import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Growth
import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Shared

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Rules
open Shared MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem ibp {f g : Signal} {p : ℂ} {v : ℂ} (hd : ∀ t > 0, HasDerivAt f (g t) t)
    (hi : IntegrableOn (fun t => weight p t * f t) (Ioi 0))
    (hj : IntegrableOn (fun t => weight p t * g t) (Ioi 0))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 v))
    (ht : Tendsto (fun t => weight p t * f t) atTop (𝓝 0)) :
    lap g p = p * lap f p - v := by
  let u := fun t => weight p t * f t
  let U := Function.update u 0 v
  have E : EqOn U u (Ioi 0) := fun t ht => Function.update_of_ne (ne_of_gt ht) _ _
  have hU : ContinuousWithinAt U (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    change Tendsto U _ (𝓝 (U 0))
    simp only [U, Function.update_self]
    have hw : Continuous (weight p) := by unfold weight; fun_prop
    have hu : Tendsto u (𝓝[>] 0) (𝓝 v) := by
      simpa [weight,u] using (hw.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul h0
    exact hu.congr' (E.symm.eventuallyEq_of_mem self_mem_nhdsWithin)
  have hD (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt U
      (weight p t * g t - p * (weight p t * f t)) t := by
    have dw : HasDerivAt (weight p) (weight p t * (-p)) t := by
      unfold weight
      simpa using! ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-p)).cexp
    apply HasDerivAt.congr_of_eventuallyEq _ (E.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht))
    convert! dw.mul (hd t ht) using 1
    ring
  have htop : Tendsto U atTop (𝓝 0) :=
    ht.congr' (E.symm.eventuallyEq_of_mem (Ioi_mem_atTop 0))
  have H := integral_Ioi_of_hasDerivAt_of_tendsto hU hD (hj.sub (hi.const_mul p)) htop
  rw [integral_sub hj (hi.const_mul p), integral_const_mul] at H
  simp only [U,Function.update_self,zero_sub] at H
  unfold lap
  linear_combination H

def weightedFn (p : ℂ) (f : Signal) (t : ℝ) := weight p t * f t

lemma conv_weight {p : ℂ} {f g : Signal} (t : ℝ) (ht : 0 < t) :
    weight p t * conv f g t =
      ∫ s in (0:ℝ)..t, (ContinuousLinearMap.mul ℝ ℂ)
        (weightedFn p g s) (weightedFn p f (t-s)) := by
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, conv,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
  change weight p t * (f (t-s)*g s) =
    (weight p s*g s)*(weight p (t-s)*f (t-s))
  have e : weight p s * weight p (t-s) = weight p t := by
    unfold weight
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [← e]
  ring

lemma product {a : ℝ} {f g : Signal} (hf : Moderate a f) (hg : Moderate a g)
    {p : ℂ} (hp : a < p.re) :
    IntegrableOn (weightedFn p (conv f g)) (Ioi 0) ∧ lap (conv f g) p = lap f p * lap g p := by
  have F : IntegrableOn (weightedFn p f) (Ioi 0) := weighted hf hp
  have G : IntegrableOn (weightedFn p g) (Ioi 0) := weighted hg hp
  let L := ContinuousLinearMap.mul ℝ ℂ
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (integrable_posConvolution G F L).congr ?_
    apply ae_of_all
    intro t
    unfold posConvolution
    by_cases ht : t ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem ht,indicator_of_mem ht]
      exact (conv_weight t ht).symm
    · rw [indicator_of_notMem ht,indicator_of_notMem ht]
  · rw [mul_comm]
    exact (setIntegral_congr_fun (measurableSet_Ioi (a := (0:ℝ)))
      (fun t ht => conv_weight (p := p) (f := f) (g := g) t ht)).trans
      (integral_posConvolution G F L)

lemma shift (f : Signal) (p b : ℂ) :
    lap (fun t => Complex.exp (b*t)*f t) p = lap f (p-b) := by
  unfold lap weight
  simp_rw [← mul_assoc, ← Complex.exp_add, show ∀ t : ℝ,
    -p*(t:ℂ)+b*t = -(p-b)*t from fun t => by ring]

lemma powers {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    lap (fun t => ↑(t ^ (s-1))) p = ↑(Real.Gamma s / p^s) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hp
  rw [one_div, Real.inv_rpow hp.le, mul_comm, ← div_eq_mul_inv] at h
  rw [← h, lap, ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp [weight,Complex.ofReal_exp,mul_comm]

def moment (f : Signal) (t : ℝ) := (t:ℂ)*f t

lemma moment_growth {a b : ℝ} {f : Signal} (hf : Moderate a f) (h : a < b) :
    Moderate b (moment f) := by
  obtain ⟨ha,hc,hi,C,hC,H⟩ := hf
  have hd : 0 < b-a := sub_pos.mpr h
  refine ⟨ha.trans h.le, Complex.continuous_ofReal.continuousOn.mul hc, ?_,
      C/(b-a),by positivity,?_⟩
  · exact hi.bdd_mul (c := 1) Complex.continuous_ofReal.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2)
  · intro t ht
    have ht' : 0 < t := by linarith
    rw [moment,norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht']
    have he : (b-a)*t ≤ Real.exp ((b-a)*t) := by linarith [Real.add_one_le_exp ((b-a)*t)]
    refine (mul_le_mul_of_nonneg_left (H t ht) ht'.le).trans ?_
    rw [show b*t = (b-a)*t + a*t by ring, Real.exp_add]
    field_simp
    rw [mul_comm t (b-a)]
    nlinarith [mul_le_mul_of_nonneg_left he hC]

lemma major {b : ℝ} {p : ℂ} (hp : b ≤ p.re) {t : ℝ} (ht : 0 < t) (f : Signal) :
    ‖weightedFn p f t‖ ≤ ‖weightedFn b f t‖ := by
  simp only [weightedFn, norm_mul,norm_weight,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hp) ht.le)) (norm_nonneg _)

def cut (f : Signal) (N : ℝ) (p : ℂ) := ∫ t in Ioc 0 N, weightedFn p f t

lemma uniform {a b : ℝ} {f : Signal} (hf : Moderate a f) (hab : a < b) :
    TendstoUniformlyOn (cut f) (lap f) atTop {p : ℂ | b < p.re} := by
  have hi : IntegrableOn (weightedFn b f) (Ioi 0) := weighted hf hab
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have hlim : Tendsto (fun N : ℝ => ∫ t in Ioi N, ‖weightedFn b f t‖) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  filter_upwards [eventually_ge_atTop (0:ℝ),hlim.eventually (gt_mem_nhds he)] with N hn hN
  intro p hp
  change b < p.re at hp
  have h : IntegrableOn (weightedFn p f) (Ioi 0) := weighted hf (hab.trans hp)
  have h' : IntegrableOn (weightedFn p f) (Ioi N) := h.mono_set (Ioi_subset_Ioi hn)
  have e : lap f p = cut f N p + ∫ t in Ioi N, weightedFn p f t := by
    rw [cut, ← setIntegral_union (show Disjoint (Ioc 0 N) (Ioi N) from Set.disjoint_left.mpr (fun t h₁ h₂ => not_lt.mpr h₁.2 h₂))
      measurableSet_Ioi (h.mono_set Ioc_subset_Ioi_self) h', Ioc_union_Ioi_eq_Ioi hn]
    rfl
  rw [dist_eq_norm,e,add_sub_cancel_left]
  exact (norm_integral_le_integral_norm _).trans_lt ((integral_mono_ae h'.norm
    (hi.mono_set (Ioi_subset_Ioi hn)).norm ((ae_restrict_mem measurableSet_Ioi).mono
      (fun t ht => major hp.le (hn.trans_lt ht) f))).trans_lt hN)

lemma derivative {a : ℝ} {f : Signal} (hf : Moderate a f) {p : ℂ} (hp : a < p.re) :
    HasDerivAt (lap f) (-lap (moment f) p) p := by
  obtain ⟨b,hb,hp'⟩ := exists_between hp
  obtain ⟨d,hd,hbd⟩ := exists_between hb
  have hm := moment_growth hf hd
  let S := {z : ℂ | b < z.re}
  have op : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hy : TendstoUniformlyOn (fun N z => -cut (moment f) N z)
      (fun z => -lap (moment f) z) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    simpa only [dist_neg_neg] using (Metric.tendstoUniformlyOn_iff.mp (uniform hm hbd) ε hε)
  refine hasDerivAt_of_tendstoUniformlyOn (f := cut f) op hy ?_
    (fun z hz => (uniform hf hb).tendsto_at hz) hp'
  apply Eventually.of_forall
  intro N z hz
  have hi : IntegrableOn (weightedFn b (moment f)) (Ioc 0 N) :=
    (weighted hm (p := b) hbd).mono_set Ioc_subset_Ioi_self
  let D := fun w t => -weightedFn w (moment f) t
  have eq : HasDerivAt (cut f N) (∫ t in Ioc 0 N, D z t) z := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w t => weightedFn w f t) (F' := D) (op.mem_nhds hz)
      ?_ ?_ ?_ ?_ hi.norm ?_).2
    · filter_upwards [op.mem_nhds hz] with w hw
      exact ((weighted hf (p := w) (hb.trans hw)).mono_set
        (Ioc_subset_Ioi_self (b := (0:ℝ)) (a := N))).aestronglyMeasurable
    · exact (weighted hf (p := z) (hb.trans hz)).mono_set Ioc_subset_Ioi_self
    · exact ((weighted hm (p := z) (hbd.trans hz)).mono_set
        (Ioc_subset_Ioi_self (b := (0:ℝ)) (a := N))).aestronglyMeasurable.neg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro w hw
      simp only [D,norm_neg]
      exact major (le_of_lt (show b < w.re from hw)) ht.1 _
    · apply ae_of_all
      intro t w _
      unfold D weightedFn weight moment
      convert! ((((hasDerivAt_id' w).neg.mul_const (t:ℂ)).cexp).mul_const (f t)) using 1
      simp only [Pi.neg_apply]
      ring
  simpa [D,cut, integral_neg] using eq

theorem holo {a : ℝ} {f : Signal} (hf : Moderate a f) {p : ℂ} (hp : a < p.re) :
    DifferentiableAt ℂ (lap f) p := (derivative hf hp).differentiableAt

lemma decay {a : ℝ} {f : Signal} (hf : Moderate a f) :
    Tendsto (fun r : ℝ => lap f r) atTop (𝓝 0) := by
  have hi : IntegrableOn (weightedFn (↑(a+1:ℝ)) f) (Ioi 0) := weighted hf (by simp)
  have e := eventually_ge_atTop (a+1)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi 0)) (F := fun r : ℝ => weightedFn r f) (f := fun _ => (0:ℂ))
    (fun t => ‖weightedFn (↑(a+1:ℝ)) f t‖)
    (e.mono fun r hr => (weighted hf (p := r) (by simp; linarith)).aestronglyMeasurable)
    (e.mono fun r hr => (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      major (p := r) hr ht f) hi.norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [weightedFn,norm_mul,norm_weight,Complex.ofReal_re,neg_mul]
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.atTop_mul_const (mem_Ioi.mp ht))).mul_const ‖f t‖)
  simpa [lap, weightedFn] using h

lemma time {a : ℝ} {f g : Signal} (hf : Moderate a f) (hg : Moderate a g)
    (hd : ∀ t > 0, HasDerivAt f (g t) t) (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {p : ℂ} (hp : a < p.re) : lap g p = p * lap f p - f 0 := by
  apply ibp hd (weighted hf hp) (weighted hg hp) h0
  obtain ⟨C,_,H⟩ := hf.2.2.2
  have hl := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hp))).const_mul C
  rw [mul_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [norm_mul,norm_weight]
  refine (mul_le_mul_of_nonneg_left (H t ht) (Real.exp_pos _).le).trans_eq ?_
  simp only [Function.comp_apply,id_eq]
  rw [mul_left_comm,← Real.exp_add]
  ring_nf

theorem certificate {a : ℝ} {f g : Signal} (hf : Moderate a f) (hg : Moderate a g) :
    (∀ p : ℂ, a < p.re → IntegrableOn (weightedFn p f) (Ioi 0) ∧
      DifferentiableAt ℂ (lap f) p ∧ HasDerivAt (lap f) (-lap (moment f) p) p) ∧
    Tendsto (fun r : ℝ => lap f r) atTop (𝓝 0) ∧
    (∀ d : Signal, Moderate a d → (∀ t > 0, HasDerivAt f (d t) t) →
      Tendsto f (𝓝[>] 0) (𝓝 (f 0)) → ∀ p : ℂ, a < p.re → lap d p = p * lap f p - f 0) ∧
    (∀ b p : ℂ, a + ‖b‖ < p.re →
      IntegrableOn (weightedFn p (fun t => Complex.exp (b*t)*f t)) (Ioi 0) ∧
      lap (fun t => Complex.exp (b*t)*f t) p = lap f (p-b)) ∧
    (∀ s p : ℝ, 0 < s → 0 < p →
      IntegrableOn (weightedFn p (fun t => ↑(t ^ (s-1)))) (Ioi 0) ∧
      lap (fun t => ↑(t ^ (s-1))) p = ↑(Real.Gamma s / p^s)) ∧
    (∀ b : ℝ, a < b → Moderate b (conv f g)) ∧
    (∀ p : ℂ, a < p.re → IntegrableOn (weightedFn p (conv f g)) (Ioi 0) ∧
      lap (conv f g) p = lap f p * lap g p) := by
  refine ⟨fun _ h => ⟨weighted hf h,holo hf h,derivative hf h⟩,decay hf,
    fun _ h hd h0 _ hp => time hf h hd h0 hp,fun b p hp => ⟨?_,shift f p b⟩,
    fun s p hs hp => ⟨?_,powers hs hp⟩,
    fun b h => Growth.growth hf hg h (product hf hg (p := b) h).1,fun _ => product hf hg⟩
  · unfold weightedFn weight
    simp_rw [← mul_assoc, ← Complex.exp_add, show ∀ t : ℝ,
      -p*(t:ℂ)+b*t = -(p-b)*t from fun t => by ring]
    exact weighted hf (p := p-b) (by rw [Complex.sub_re]; linarith [Complex.re_le_norm b])
  · apply Integrable.of_integral_ne_zero
    change lap (fun t => ↑(t ^ (s-1))) p ≠ 0
    rw [powers hs hp,Complex.ofReal_ne_zero]
    exact (div_pos (Real.Gamma_pos_of_pos hs) (Real.rpow_pos_of_pos hp _)).ne'

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Rules
