import Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Shared

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Rules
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

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Rules
