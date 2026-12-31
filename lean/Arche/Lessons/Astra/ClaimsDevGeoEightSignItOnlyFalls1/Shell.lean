import Arche.Lessons.Astra.GeoEight1.Magic

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls1.Shell
noncomputable section

open Complex Set MeasureTheory Filter Topology
open scoped Real
open Arche.Lessons.Astra.GeoEight1
open Laplace

lemma pole (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | -1 < s.re}) (a b : ℝ)
    (F : ℝ → ℂ) (hf : ContinuousOn F (Ioi 0))
    (hb : ∃ M : ℝ, ∀ t : ℝ, 0 < t → ‖F t - ↑(a*t + b*Real.exp (2*π*t) : ℝ)‖ ≤ M)
    (he : ∀ s : ℝ, 2 < s → h s = S s * L F s) :
    h 2 = 0 ∧ HasDerivAt (fun s : ℝ => (h s).re) (π*b) 2 := by
  let R (t : ℝ) := F t - ↑(a*t + b*Real.exp (2*π*t) : ℝ)
  obtain ⟨M,hM⟩ := hb
  have hm : ∀ t, 0 < t → ‖R t‖ ≤ M := hM
  have hc : ContinuousOn R (Ioi 0) := hf.sub (by fun_prop)
  have hr (t : ℝ) : F t = R t + a*t + b * (Real.exp (π*2*t) : ℂ) := by
    unfold R
    rw [mul_comm π (2:ℝ)]
    push_cast
    ring
  have ident : ∀ s : ℝ, 0 < s → ((s:ℂ)-↑(2:ℝ)) * h s = S s * model a b 2 s R := by
    apply continuation hc hm _ hh
    intro s hs
    rw [← decompose hc hm F a b 2 hr (by linarith : 0 < s) hs, he s hs, mul_left_comm]
  have d : HasDerivAt (fun x : ℝ => Real.sin (π*x/2)) (-(π/2)) 2 := by
    simpa using (((hasDerivAt_id' (2:ℝ)).const_mul π).div_const 2).sin
  have ds : Tendsto (fun s : ℝ => Real.sin (π*s/2)/(s-2)) (𝓝[≠] 2) (𝓝 (-(π/2))) := by
    have hd := d.tendsto_slope
    rw [show slope (fun x : ℝ => Real.sin (π*x/2)) 2 = _ from funext (slope_def_field _ _)] at hd
    simpa using hd
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm2 : ContinuousAt (fun z : ℂ => model a b 2 z R) ↑(2:ℝ) := by
    have hl : ContinuousAt (L R) ↑(2:ℝ) := (analytic hc hm).continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds (show (0:ℝ)< ((2:ℝ):ℂ).re by norm_num))
    unfold model
    fun_prop (disch := norm_num [hp])
  have ht : Tendsto ofReal (𝓝[≠] (2:ℝ)) (𝓝 ↑(2:ℝ)) :=
    continuous_ofReal.continuousWithinAt.tendsto
  have lim : Tendsto (fun s:ℝ => h ↑s / ↑(s-2 : ℝ)) (𝓝[≠] 2) (𝓝 ↑(π*b)) := by
    have e : ↑(π*b) = (4:ℂ) * (↑(-(π/2)) : ℂ)^2 * model a b 2 ↑(2:ℝ) R := by
      simp only [model, sub_self, zero_mul, zero_add]
      push_cast
      field_simp
      ring
    rw [e]
    apply (((((continuous_ofReal.tendsto _).comp ds).pow 2).const_mul (4:ℂ)).mul
      (hm2.tendsto.comp ht)).congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ)<2 by norm_num))] with s hn hs
    have hn' : (s:ℂ) - ↑(2:ℝ) ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne hn)
    have hi := ident s hs
    unfold S at hi
    simp only [Function.comp_apply, ofReal_div, ofReal_sin, ofReal_mul, ofReal_sub]
    rw [show ((2:ℝ):ℂ) = 2 by norm_num] at *
    field_simp
    linear_combination -hi
  have hz : Tendsto (fun s:ℝ => ↑(s-2 : ℝ) : ℝ → ℂ) (𝓝[≠] 2) (𝓝 0) := by
    simpa only [ofReal_sub, sub_self] using (ht.sub_const ↑(2:ℝ))
  have h2 : h ↑(2:ℝ) = 0 := by
    have hh2 : ContinuousAt h ↑(2:ℝ) :=
      hh.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        (show (-1:ℝ) < ((2:ℝ):ℂ).re by norm_num))
    apply tendsto_nhds_unique (hh2.tendsto.comp ht)
    have h0 := lim.mul hz
    rw [mul_zero] at h0
    apply h0.congr'
    filter_upwards [self_mem_nhdsWithin] with s hn
    exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr (sub_ne_zero.mpr hn))
  refine ⟨by simpa using h2, hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  rw [show slope (fun s : ℝ => (h s).re) 2 = _ from funext (slope_def_field _ _)]
  simpa only [h2, zero_re, sub_zero, div_ofReal_re, ofReal_re] using
    (show Tendsto (fun s:ℝ => (h ↑s / ↑(s-2 : ℝ)).re) (𝓝[≠] 2) (𝓝 (↑(π*b) : ℂ).re) from lim.re)

lemma sides (f : ℝ → ℝ) (a : ℝ) (hz : f 2 = 0) (hd : HasDerivAt f a 2) :
    (0 < a → ∃ d : ℝ, 0 < d ∧ ∀ s, 2-d < s → s < 2 → f s < 0) ∧
    (a < 0 → ∃ d : ℝ, 0 < d ∧ ∀ s, 2 < s → s < 2+d → f s < 0) := by
  constructor
  · intro ha
    obtain ⟨d,h,e⟩ := Metric.mem_nhdsWithin_iff.mp
      (hd.tendsto_slope.eventually (lt_mem_nhds ha))
    refine ⟨d,h,fun s hs hs' => ?_⟩
    have H : 0 < slope f 2 s := e ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,hs'.ne⟩
    rw [slope_def_field,hz,sub_zero] at H
    exact (div_pos_iff.mp H).resolve_left (by rintro ⟨_,u⟩; linarith) |>.1
  intro ha
  obtain ⟨d,h,e⟩ := Metric.mem_nhdsWithin_iff.mp
    (hd.tendsto_slope.eventually (gt_mem_nhds ha))
  refine ⟨d,h,fun s hs hs' => ?_⟩
  have H : slope f 2 s < 0 := e ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,hs.ne'⟩
  rw [slope_def_field,hz,sub_zero] at H
  exact (div_neg_iff.mp H).resolve_left (by rintro ⟨_,u⟩; linarith) |>.1

open Paths Level
def plus (s : ℝ) := (h 1 phi s).re
def minus (s : ℝ) := (h (-1) psi s).re
def sum (c s : ℝ) := plus s + c * minus s

theorem certificate (c : ℝ) :
    (∀ x : Shared.E 8, function 1 phi x = ↑(plus (‖x‖^2)) ∧
      function (-1) psi x = ↑(minus (‖x‖^2))) ∧
    (0 ≤ c → ∀ s : ℝ, 2 ≤ s → plus s - c * minus s ≤ 0) ∧
    sum c 2 = 0 ∧ HasDerivAt (sum c) (π * (c - 36/π^2)) 2 ∧
    (36/π^2 < c → ∃ d : ℝ, 0 < d ∧ ∀ s, 2-d < s → s < 2 → sum c s < 0) ∧
    (c < 36/π^2 → ∃ d : ℝ, 0 < d ∧ ∀ s, 2 < s → s < 2+d → sum c s < 0) := by
  obtain ⟨⟨C,d⟩,⟨D,g⟩,⟨M,m⟩⟩ := Minus.solution
  obtain ⟨⟨C',d'⟩,⟨D',g'⟩,⟨M',m'⟩⟩ := Plus.solution
  obtain ⟨B,hB⟩ := Origin.globalBound d (fun t => (Real.exp (2*π*t) : ℂ)) (by fun_prop) m
  obtain ⟨B',hB'⟩ := Origin.globalBound d'
    (fun t => ↑(8640/π*t : ℝ) - ↑(36/π^2 * Real.exp (2*π*t) : ℝ)) (by fun_prop)
    (M := M') (fun t ht => by rw [sub_sub_eq_add_sub]; exact m' t ht)
  obtain ⟨hd,_,ed⟩ := Double.certificate d
  obtain ⟨hd',_,ed'⟩ := Double.certificate d'
  obtain ⟨zm,dm⟩ := pole (h (-1) psi) hd 0 1 (fun t => Phi (-1) psi (ray t))
    (Origin.cont d) ⟨B,fun t ht => by simpa using hB t ht⟩ (fun s hs => (ed D g s hs).2)
  obtain ⟨zp,dp⟩ := pole (h 1 phi) hd' (8640/π) (-(36/π^2)) (fun t => Phi 1 phi (ray t))
    (Origin.cont d') ⟨B',fun t ht => by
      rw [neg_mul, ← sub_eq_add_neg, ofReal_sub]
      exact hB' t ht⟩ (fun s hs => (ed' D' g' s hs).2)
  have hz : sum c 2 = 0 := by simp [sum,plus,minus,zp,zm]
  have der : HasDerivAt (sum c) (π * (c - 36/π^2)) 2 := by
    rw [show π * (c - 36/π^2) = π * (-(36/π^2)) + c * (π * 1) by ring]
    exact dp.add (dm.const_mul c)
  obtain ⟨l,r⟩ := sides _ _ hz der
  refine ⟨?_,?_,hz,der,fun hc => l (mul_pos Real.pi_pos (sub_pos.mpr hc)),
    fun hc => r (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hc))⟩
  · intro x
    have hs : -1 < ‖x‖^2 := by nlinarith [sq_nonneg ‖x‖]
    have ep := Reflect.real _ hd' (fun t ht => by simpa using (Signs.large t ht).1.1) _ hs
    have em := Reflect.real _ hd (fun t ht => (Signs.large t ht).2.1) _ hs
    unfold function plus minus
    rw [Magic.radial]
    constructor <;> apply Complex.ext <;> simp only [ofReal_re, ofReal_im, ep, em]
  intro hc s hs
  rcases hs.eq_or_lt with rfl | hs
  · simp [plus,minus,zp,zm]
  obtain ⟨⟨_,u⟩,_,v⟩ := Signs.large s hs
  simp at u
  exact sub_nonpos.mpr (u.trans (mul_nonneg hc v))

end
end Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls1.Shell
