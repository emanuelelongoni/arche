import Arche.Lessons.FourierSeries.Isoperimetric
import Arche.Lessons.Next.CxWaves.SmoothConverse

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Shares
open Arche.Lessons.FourierSeries Smooth Arche.Lessons.Next.CxWaves.Localisation
open Arche.Lessons.Next.CxWaves.SmoothConverse (iteratedDeriv_periodic)
open scoped Real Topology ComplexConjugate
open Filter Set
noncomputable section
variable {f : ℝ → ℂ} (h : ContDiff ℝ 1 f) (hp : Function.Periodic f 1) (hu : ∀ x, ‖f x‖ = 1)

def turns (f : ℝ → ℂ) := ∫ x in (0:ℝ)..1, deriv f x / f x

include h hp hu in
lemma lifting : ∃ n : ℤ, turns f = w*n ∧
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, f t = Complex.exp (w*g t)) ∧ ∀ t, g (t+1) = g t + n := by
  have ne (t) : f t ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let u := fun x => deriv f x / f x
  have cu : Continuous u := (h.continuous_deriv le_rfl).div h.continuous ne
  have pu : Function.Periodic u 1 := by
    intro t
    have dp := iteratedDeriv_periodic hp 1 t
    simp only [iteratedDeriv_one] at dp
    simp only [u,hp t,dp]
  let G := fun t => (∫ s in (0:ℝ)..t, u s) + Complex.log (f 0)
  have dG (t) : HasDerivAt G (u t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cu.intervalIntegrable _ _)
      (cu.stronglyMeasurableAtFilter _ _) cu.continuousAt).add_const _
  have dz (t) : HasDerivAt (fun x => f x * Complex.exp (-G x)) 0 t := by
    convert ((h.differentiable one_ne_zero t).hasDerivAt.mul (dG t).neg.cexp) using 1
    unfold u
    field_simp [ne t]
    ring
  have proj (t) : f t = Complex.exp (G t) := by
    have e := is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt) (fun t => (dz t).deriv) t 0
    simp only [Complex.exp_neg,show G 0 = Complex.log (f 0) by simp [G],Complex.exp_log (ne 0),
      mul_inv_cancel₀ (ne 0)] at e
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp e
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((proj 1).symm.trans ((show f 1 = f 0 by simpa using hp 0).trans (proj 0)))
  have wind : turns f = w*n := by
    simp only [G,intervalIntegral.integral_same, zero_add] at hn
    unfold turns w
    change (∫ s in (0:ℝ)..1, u s) = _
    linear_combination hn
  let g := fun t => (G t).im / (2*π)
  refine ⟨n,wind,g, ((continuous_iff_continuousAt.mpr fun t => (dG t).continuousAt).im.div_const _),?_,?_⟩
  · intro t
    have r := hu t
    rw [proj,Complex.norm_exp,Real.exp_eq_one_iff] at r
    rw [proj]
    congr 1
    unfold w g
    apply Complex.ext <;> simp [r,Complex.div_im,Complex.div_re]
    field_simp
  intro t
  have e : G (t+1) = G t + turns f := by
    have a := pu.intervalIntegral_add_eq t 0
    rw [zero_add] at a
    unfold G
    rw [← intervalIntegral.integral_add_adjacent_intervals (cu.intervalIntegrable 0 t)
      (cu.intervalIntegrable t (t+1)),a,add_right_comm]
    rfl
  unfold g
  rw [e,wind,w]
  simp
  field_simp

include h hp hu in
lemma series {n : ℤ} (wind : turns f = w*n) :
    HasSum (fun k => ‖coeff f k‖^2) 1 ∧
    HasSum (fun k : ℤ => (k:ℝ)*‖coeff f k‖^2) (n:ℝ) := by
  let F₀ := circle f h.continuous hp
  have hc := h.continuous_deriv le_rfl
  have pd : Function.Periodic (deriv f) 1 := fun x => by
    simpa using iteratedDeriv_periodic hp 1 x
  let F₁ := circle (deriv f) hc pd
  have d : D F₀ F₁ := fun x => (h.differentiable one_ne_zero x).hasDerivAt
  have eqc : a F₀ = coeff f := funext (a_circle h.continuous hp)
  constructor
  · have e := Wirtinger.parseval F₀
    have h1 : ∀ t, ‖F₀ t‖ = 1 := by
      intro t
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
      exact hu x
    unfold Wirtinger.energy at e
    simp only [h1,one_pow] at e
    rw [eqc] at e
    simpa [μ] using e
  have e := Isoperimetric.cross F₀ F₁
  have integ : (∫ t, F₁ t * conj (F₀ t) ∂μ) = w*n := by
    rw [← wind, turns]
    refine (integral_circle ⟨fun t => F₁ t * conj (F₀ t),by fun_prop⟩).trans ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    change deriv f x * conj (f x) = deriv f x / f x
    have eq : f x * conj (f x) = 1 := by rw [Complex.mul_conj', hu];simp
    rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right eq]
  rw [integ] at e
  have e' : HasSum (fun k : ℤ => w * ((k:ℂ)*↑(‖coeff f k‖^2))) (w*n) := by
    convert e using 1
    ext1 k
    rw [parts d, mul_assoc (w*k), Complex.mul_conj',Complex.ofReal_pow,mul_assoc]
    rw [eqc]
  have u := e'.mul_left w⁻¹
  simp only [inv_mul_cancel_left₀ wn] at u
  simpa [← Complex.ofReal_pow] using Complex.hasSum_re u

def model (t : ℝ) := Complex.exp (w * (Real.sin (2*π*t) : ℂ))

lemma smooth_model : ContDiff ℝ 1 model ∧ Function.Periodic model 1 ∧ ∀ x, ‖model x‖ = 1 := by
  refine ⟨by unfold model; change ContDiff ℝ 1 (fun t : ℝ => Complex.exp (w * Complex.ofRealCLM (Real.sin (2*π*t)))); fun_prop, fun x => ?_,fun x => ?_⟩
  · simp [model,mul_add,Real.sin_add_two_pi]
  simp [model,Complex.norm_exp,w,-Complex.ofReal_sin]

lemma growth (M C : ℝ) : ∃ t : ℝ, 0 ≤ t ∧ C * Real.exp (M*t) <
    Real.exp (π * (Real.exp t - Real.exp (-t))) := by
  let t := 4*(|M|+|C|+1)
  have ht : 0 ≤ t := by unfold t;positivity
  refine ⟨t,ht,?_⟩
  rw [← lt_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  have ht1 : 4 ≤ t := by unfold t; linarith [abs_nonneg M,abs_nonneg C]
  have ht2 : M + |C| + 1 ≤ t/4 := by unfold t; linarith [le_abs_self M]
  have e2 := Real.pow_div_factorial_le_exp t ht 2
  norm_num [Nat.factorial] at e2
  have en := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have u : 0 ≤ Real.exp t - Real.exp (-t) := by linarith [Real.add_one_le_exp t]
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le u,
    mul_le_mul_of_nonneg_right ht2 ht, le_abs_self C, abs_nonneg C]

open Complex

set_option maxHeartbeats 600000 in
lemma infinitely_many : (Function.support (coeff model)).Infinite := by
  intro hfin
  let S := hfin.toFinset
  obtain ⟨h,hp,_⟩ := smooth_model
  let F₀ := circle model h.continuous hp
  have eqc : a F₀ = coeff model := funext (a_circle h.continuous hp)
  have fs : Summable (fun i => ‖a F₀ i‖) := by
    rw [eqc]
    exact summable_of_ne_finset_zero (s := S) fun i hi => by
      have : coeff model i = 0 := by simpa [S,Function.mem_support] using hi
      rw [this,norm_zero]
  let g := fun z : ℂ => ∑ k ∈ S, coeff model k * Complex.exp (w * k * z)
  let v := fun z : ℂ => Complex.exp (w * Complex.sin (2 * π * z))
  have onR (x : ℝ) : g x = v x := by
    have e := (hasSum_apply (Smooth.uniform F₀ fs) (x : T)).tsum_eq
    rw [eqc, tsum_eq_sum (s := S) (fun i hi => by
      have hz : coeff model i = 0 := by simpa [S,Function.mem_support] using hi
      simp [hz])] at e
    change (∑ k ∈ S, coeff model k * Smooth.e k (x : T)) = model x at e
    simp_rw [e_coe] at e
    have ex : v x = model x := by simp [model,v]
    rw [ex]
    exact e
  have everywhere : g = v := by
    have ht : Tendsto ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      simpa using (continuous_ofReal.continuousWithinAt (x := (0:ℝ)) (s := {0}ᶜ)).tendsto_nhdsWithin
        (t := {(0:ℂ)}ᶜ) (fun x hx => by simpa using hx)
    have dg : Differentiable ℂ g := by unfold g; fun_prop
    have dv : Differentiable ℂ v := by unfold v; fun_prop
    apply (dg.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
      (dv.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 0)
    intro hn
    obtain ⟨t,ht⟩ := (ht.eventually hn).exists
    exact ht (onR t)
  let M := ∑ k ∈ S, |(k:ℝ)|
  let C := ∑ k ∈ S, ‖coeff model k‖
  obtain ⟨t,ht,hgt⟩ := growth M C
  let z : ℂ := t/w
  have wz : w*z = t := mul_div_cancel₀ _ wn
  have small : ‖g z‖ ≤ C * Real.exp (M*t) := by
    unfold C g
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have le : (i:ℝ) ≤ M := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k : ℤ => |(k:ℝ)|) (fun _ _ => abs_nonneg _) hi)
    rw [norm_mul,norm_exp,mul_right_comm,wz,Complex.mul_re]
    simp only [ofReal_re,ofReal_im,intCast_re,intCast_im,zero_mul,sub_zero]
    rw [mul_comm t]
    gcongr
  have big : ‖v z‖ = Real.exp (π * (Real.exp t - Real.exp (-t))) := by
    have e : 2 * (π:ℂ) * z * I = t := by rw [mul_right_comm];exact wz
    unfold v
    rw [norm_exp,Complex.sin, neg_mul, e]
    rw [← ofReal_neg, ← ofReal_exp, ← ofReal_exp]
    simp only [w,mul_re,mul_im,sub_re,sub_im,ofReal_im,ofReal_re,I_re,I_im, div_ofNat_re,div_ofNat_im,show (2:ℂ).re = 2 by norm_num]
    ring_nf
  rw [everywhere,big] at small
  exact hgt.not_ge small

include h hp hu in
lemma main : ∃ n : ℤ, turns f = w*n ∧
    (∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, f t = Complex.exp (w*g t)) ∧ ∀ t, g (t+1) = g t + n) ∧
    HasSum (fun k => ‖coeff f k‖^2) 1 ∧
    HasSum (fun k : ℤ => (k:ℝ)*‖coeff f k‖^2) (n:ℝ) ∧
    ((∑' k : ℤ, |(k:ℝ)| *‖coeff f k‖^2) < 1 →
      ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g 1 ∧ ∀ t, f t = Complex.exp (w*g t)) := by
  obtain ⟨n,wind,g,c,proj,inc⟩ := lifting h hp hu
  obtain ⟨mass,e⟩ := series h hp hu wind
  refine ⟨n,wind,⟨g,c,proj,inc⟩,mass,e,fun small => ⟨g,c,?_,proj⟩⟩
  have b := norm_tsum_le_tsum_norm e.summable.norm
  rw [e.tsum_eq] at b
  simp only [Real.norm_eq_abs, abs_mul, abs_pow,abs_norm] at b
  have ne : |(n:ℝ)| < 1 := b.trans_lt small
  have nn : |n| < 1 := by exact_mod_cast ne
  have z : n = 0 := by rw [abs_lt] at nn; omega
  intro t
  simp [inc,z]

theorem certificate :
    (∀ f : ℝ → ℂ, ContDiff ℝ 1 f → Function.Periodic f 1 → (∀ x, ‖f x‖ = 1) →
      ∃ n : ℤ, turns f = w*n ∧
        (∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, f t = Complex.exp (w*g t)) ∧ ∀ t, g (t+1) = g t + n) ∧
        HasSum (fun k => ‖coeff f k‖^2) 1 ∧
        HasSum (fun k : ℤ => (k:ℝ)*‖coeff f k‖^2) (n:ℝ) ∧
        ((∑' k : ℤ, |(k:ℝ)| *‖coeff f k‖^2) < 1 →
          ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g 1 ∧ ∀ t, f t = Complex.exp (w*g t))) ∧
    (ContDiff ℝ 1 model ∧ Function.Periodic model 1 ∧ ∀ x, ‖model x‖ = 1) ∧
    (Function.support (coeff model)).Infinite :=
  ⟨fun _ => main,smooth_model,infinitely_many⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf1.Shares
