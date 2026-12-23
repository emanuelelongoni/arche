import Mathlib

open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Beta

noncomputable def K (x t : ℝ) := exp (-t) * t^(x-1)
noncomputable def W (y x t : ℝ) := (1-t)^(y-1) * t^(x-1)
noncomputable def B (y x : ℝ) := ∫ t in Ioo (0:ℝ) 1, W y x t

lemma scale {u : ℝ} (hu : 0 < u) (x y : ℝ) :
    (∫ s in (0:ℝ)..u, K x s * K y (u-s)) = K (x+y) u * B y x := by
  have sub := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (fun s => K x s * K y (u-s)) u
  rw [mul_zero, mul_one, smul_eq_mul] at sub
  rw [← sub, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, B,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have h := hv.1
  have k := sub_pos.mpr hv.2
  have e : exp (-(u*v)) * exp (-(u-u*v)) = exp (-u) := by
    rw [← exp_add]; congr 1; ring
  have p : u^(x+y-1) = u * u^(x-1) * u^(y-1) := by
    rw [show x+y-1 = 1+(x-1)+(y-1) by ring, rpow_add hu, rpow_add hu, rpow_one]
  unfold K W
  rw [p, ← e, mul_rpow hu.le h.le,
    show (u-u*v)^(y-1) = u^(y-1)*(1-v)^(y-1) by
      rw [← mul_rpow hu.le k.le, mul_sub, mul_one]]
  ring

/-- ana.gamma.beta.proof-by-a-double-integral. Indicators impose 0 < s < u. -/
theorem doubleIntegral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in (0:ℝ)..1, t^(x-1)*(1-t)^(y-1)) = Gamma x * Gamma y / Gamma (x+y) := by
  let f := (Ioi 0).indicator (K x)
  let g := (Ioi 0).indicator (K y)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Ioi).2
    (GammaIntegral_convergent hx)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2
    (GammaIntegral_convergent hy)
  have first : Gamma x * Gamma y = ∫ s, ∫ u, f s * g (u-s) := by
    simp_rw [integral_const_mul, integral_sub_right_eq_self, integral_mul_const]
    rw [show (∫ s, f s) = Gamma x by
          rw [Gamma_eq_integral hx]; exact integral_indicator measurableSet_Ioi,
        show (∫ t, g t) = Gamma y by
          rw [Gamma_eq_integral hy]; exact integral_indicator measurableSet_Ioi]
  have swap : (∫ s, ∫ u, f s * g (u-s)) = ∫ u, ∫ s, f s * g (u-s) :=
    (integral_integral_swap (hf.convolution_integrand L hg)).symm
  have second : (∫ u, ∫ s, f s * g (u-s)) = Gamma (x+y) * B y x := by
    change (∫ u, convolution f g L volume u) = _
    unfold f g
    rw [← posConvolution_eq_convolution_indicator (K x) (K y) L volume, posConvolution, integral_indicator measurableSet_Ioi,
      Gamma_eq_integral (add_pos hx hy), ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => scale hu x y
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    first, swap, second, mul_div_cancel_left₀ _ (Gamma_pos_of_pos (add_pos hx hy)).ne']
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _


lemma integrable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (W y x) (Ioo 0 1) := by
  have i := Complex.betaIntegral_convergent (u := x) (v := y) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at i
  apply i.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have e : ((W y x t : ℝ) : ℂ) = (t:ℂ)^((x:ℂ)-1)*(1-(t:ℂ))^((y:ℂ)-1) := by
    unfold W
    rw [mul_comm, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    rfl
  change Complex.re _ = _
  rw [← e, Complex.ofReal_re]

lemma positive {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < B y x := by
  have h : ∀ t ∈ Ioo (0:ℝ) 1, 0 < W y x t := fun t ht =>
    mul_pos (rpow_pos_of_pos (sub_pos.mpr ht.2) _) (rpow_pos_of_pos ht.1 _)
  have k : Ioo (0:ℝ) 1 ⊆ Function.support (W y x) := fun t ht => (h t ht).ne'
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (integrable hx hy)).2
  · rw [inter_eq_self_of_subset_right k]
    simp
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (h t ht).le

lemma step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    B y (x+1) = x/(x+y)*B y x := by
  let d := fun t => x * (W y x t - W y (x+1) t) - y * W y (x+1) t
  have i := integrable hx hy
  have j := integrable (add_pos hx one_pos) hy
  have hd : IntegrableOn d (Ioo 0 1) := ((i.sub j).const_mul x).sub (j.const_mul y)
  have der : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s : ℝ => s^x*(1-s)^y) (d t) t := by
    intro t ht
    have h := ht.1
    have k := sub_pos.mpr ht.2
    have a := hasDerivAt_rpow_const (p := x) (Or.inl h.ne')
    have b := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := y) (Or.inl k.ne')
    convert a.mul b using 1
    unfold d W
    rw [add_sub_cancel_right, show t^x = t^(x-1)*t by rw [← rpow_add_one h.ne', sub_add_cancel],
      show (1-t)^y = (1-t)^(y-1)*(1-t) by rw [← rpow_add_one k.ne', sub_add_cancel]]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (by fun_prop) der ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hd)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at e
  unfold d at e
  have ii : IntegrableOn (fun t => x * (W y x t - W y (x+1) t)) (Ioo 0 1) := (i.sub j).const_mul x
  rw [integral_sub ii (j.const_mul y), integral_const_mul,
    integral_sub i j, integral_const_mul] at e
  simp only [sub_self, zero_rpow hy.ne', zero_rpow hx.ne', mul_zero, zero_mul] at e
  unfold B
  field_simp
  linarith

lemma one {y : ℝ} (hy : 0 < y) : B y 1 = 1/y := by
  unfold B W
  simp only [sub_self, rpow_zero, mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(y-1)), sub_self, sub_zero,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow, zero_rpow hy.ne', sub_zero]

lemma means {μ : Measure ℝ} {p q r : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (ip : Integrable p μ) (iq : Integrable q μ) (ir : Integrable r μ)
    (hp : 0 < ∫ t, p t ∂μ) (hq : 0 < ∫ t, q t ∂μ)
    (hm : ∀ᵐ t ∂μ, 0 < p t ∧ 0 < q t ∧ r t = p t ^ a * q t ^ b) :
    (∫ t, r t ∂μ) ≤ (∫ t, p t ∂μ)^a * (∫ t, q t ∂μ)^b := by
  let A := ∫ t, p t ∂μ
  let B := ∫ t, q t ∂μ
  change 0 < A at hp
  change 0 < B at hq
  have cmp : (fun t => r t / (A^a * B^b)) ≤ᵐ[μ]
      fun t => a * (p t / A) + b * (q t / B) := by
    filter_upwards [hm] with t ht
    obtain ⟨h,k,e⟩ := ht
    have m := geom_mean_le_arith_mean2_weighted ha hb (div_pos h hp).le (div_pos k hq).le hab
    rw [div_rpow h.le hp.le, div_rpow k.le hq.le, div_mul_div_comm] at m
    simpa only [e] using m
  have h := integral_mono_ae (ir.div_const _) (((ip.div_const A).const_mul a).add
    ((iq.div_const B).const_mul b)) cmp
  simp only [Pi.add_apply] at h
  rw [integral_div, integral_add ((ip.div_const A).const_mul a) ((iq.div_const B).const_mul b),
    integral_const_mul, integral_const_mul, integral_div, integral_div] at h
  change (∫ t, r t ∂μ) / (A^a * B^b) ≤ a * (A/A) + b * (B/B) at h
  rw [div_self hp.ne', div_self hq.ne', mul_one, mul_one, hab, div_le_one (by positivity)] at h
  exact h

lemma mix {w t x y a b : ℝ} (hw : 0 < w) (ht : 0 < t) (hab : a+b = 1) :
    w * t^(a*x+b*y-1) = (w*t^(x-1))^a * (w*t^(y-1))^b := by
  rw [mul_rpow hw.le (by positivity), mul_rpow hw.le (by positivity),
    ← rpow_mul ht.le, ← rpow_mul ht.le, mul_mul_mul_comm, ← rpow_add hw,
    hab, rpow_one, ← rpow_add ht]
  congr 2
  linarith

lemma convex {y : ℝ} (hy : 0 < y) : ConvexOn ℝ (Ioi 0) (log ∘ B y) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx z hz a b ha hb hab
  have ht : 0 < a*x+b*z := (convex_Ioi (0:ℝ)) hx hz ha hb hab
  have m : B y (a*x+b*z) ≤ B y x ^ a * B y z ^ b := by
    apply means ha hb hab (integrable hx hy) (integrable hz hy) (integrable ht hy)
      (positive hx hy) (positive hz hy)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
    have h1 := h.1
    have h2 := sub_pos.mpr h.2
    unfold W
    exact ⟨by positivity, by positivity, mix (by positivity) h1 hab⟩
  have h := log_le_log (positive ht hy) m
  rw [log_mul (rpow_pos_of_pos (positive hx hy) a).ne'
    (rpow_pos_of_pos (positive hz hy) b).ne', log_rpow (positive hx hy),
    log_rpow (positive hz hy)] at h
  exact h

noncomputable def F (y x : ℝ) := Gamma (x+y)*B y x/Gamma y

lemma expand {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log (F y x) = log (Gamma (x+y)) + log (B y x) - log (Gamma y) := by
  have p := Gamma_pos_of_pos (add_pos hx hy)
  have q := positive hx hy
  rw [F, log_div (mul_pos p q).ne' (Gamma_pos_of_pos hy).ne', log_mul p.ne' q.ne']

/-- ana.gamma.beta.proof-by-uniqueness. The normalized integral is log convex
and satisfies the two normalization identities. -/
theorem uniqueness {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in (0:ℝ)..1, t^(x-1)*(1-t)^(y-1)) = Gamma x * Gamma y / Gamma (x+y) := by
  have hc : ConvexOn ℝ (Ioi 0) (log ∘ F y) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro u hu v hv a b ha hb hab
    change 0 < u at hu
    change 0 < v at hv
    have ht : 0 < a*u+b*v := (convex_Ioi (0:ℝ)) hu hv ha hb hab
    have h := convexOn_log_Gamma.2 (x := u+y) (y := v+y)
      (add_pos hu hy) (add_pos hv hy) ha hb hab
    have k := (convex hy).2 hu hv ha hb hab
    simp only [Function.comp_apply, smul_eq_mul] at h k ⊢
    rw [expand ht hy, expand hu hy, expand hv hy,
      show a*u+b*v+y = a*(u+y)+b*(v+y) by linarith [congrArg (fun t => t*y) hab]]
    linarith [congrArg (fun t => t*log (Gamma y)) hab]
  have hr : ∀ {u}, 0 < u → F y (u+1) = u*F y u := by
    intro u hu
    unfold F
    rw [show u+1+y = u+y+1 by ring, Gamma_add_one (add_pos hu hy).ne', step hu hy]
    have p := Gamma_pos_of_pos hy
    field_simp
  have ho : F y 1 = 1 := by
    rw [F, one hy, add_comm, Gamma_add_one hy.ne']
    have p := Gamma_pos_of_pos hy
    field_simp
  have hp : ∀ {u}, 0 < u → 0 < F y u := fun {u} h =>
    div_pos (mul_pos (Gamma_pos_of_pos (add_pos h hy)) (positive h hy)) (Gamma_pos_of_pos hy)
  have he : F y x = Gamma x := eq_Gamma_of_log_convex hc hr hp ho hx
  rw [F, div_eq_iff (Gamma_pos_of_pos hy).ne'] at he
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← he,
    mul_div_cancel_left₀ _ (Gamma_pos_of_pos (add_pos hx hy)).ne']
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _

end Arche.Lessons.GammaFunction.Beta
