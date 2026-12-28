import Arche.Lessons.Astra.GeoEight1.Double

noncomputable section
open Complex Set MeasureTheory Filter Topology
open scoped Real
namespace Arche.Lessons.Astra.GeoEight1.Laplace

def K (s : ℂ) (t : ℝ) : ℂ := cexp (-(π:ℂ)*s*t)
def L (F : ℝ → ℂ) (s : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), F t * K s t

lemma kr (s t : ℝ) : K s t = (Real.exp (-(π*s)*t) : ℂ) := by
  simp [K]

lemma kn (s : ℂ) (t : ℝ) : ‖K s t‖ = Real.exp (-(π*s.re)*t) := by
  simp [K, norm_exp]

variable {R : ℝ → ℂ} {M : ℝ}

lemma intK (hc : ContinuousOn R (Ioi 0)) (hb : ∀ t, 0 < t → ‖R t‖ ≤ M)
    {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t => R t * K s t) (Ioi 0) := by
  have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos Real.pi_pos hs)) 0).const_mul M
  refine he.mono' ((hc.mul (show ContinuousOn (K s) (Ioi 0) by unfold K; fun_prop)).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [norm_mul, kn, ofReal_re]
  exact mul_le_mul_of_nonneg_right (hb t ht) (Real.exp_pos _).le

lemma bound (hc : ContinuousOn R (Ioi 0)) (hb : ∀ t, 0 < t → ‖R t‖ ≤ M)
    {s : ℝ} (hs : 0 < s) : ‖L R s‖ ≤ M / (π*s) := by
  have hn := neg_lt_zero.mpr (mul_pos Real.pi_pos hs)
  have he := (integrableOn_exp_mul_Ioi hn 0).const_mul M
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (intK hc hb hs).norm he ?_).trans ?_)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    rw [norm_mul, kn, ofReal_re]
    exact mul_le_mul_of_nonneg_right (hb t ht) (Real.exp_pos _).le
  · rw [integral_const_mul, integral_exp_mul_Ioi hn]
    simp [div_eq_mul_inv]

lemma analytic (hc : ContinuousOn R (Ioi 0)) (hb : ∀ t, 0 < t → ‖R t‖ ≤ M) :
    DifferentiableOn ℂ (L R) {s | 0 < s.re} := by
  let w (t : ℝ) := R t * K 1 t
  have hw : IntegrableOn w (Ioi 0) := by simpa [w] using intK hc hb one_pos
  have he (s : ℂ) (t : ℝ) : w t * Paths.ker s (Paths.ray t) = R t * K (s+1) t := by
    unfold w
    rw [mul_assoc, K, Paths.ker, ← Complex.exp_add, K, Paths.ray]
    congr 2
    linear_combination ((π : ℂ) * s * t) * I_sq
  have hd : DifferentiableOn ℂ (fun s => ∫ t in Ioi 0, w t * Paths.ker s (Paths.ray t))
      Holomorphic.D := by
    apply Holomorphic.exhaustion (s := Ioi 0) measurableSet_Ioi (fun _ h => h) hw (by unfold Paths.ray; fun_prop)
    intro x hx
    change -1 < x.re at hx
    let a := (x.re + 1) / 2
    have ha : 0 < a := by unfold a; linarith
    refine ⟨{y : ℂ | a < y.re + 1}, (isOpen_lt continuous_const
      (continuous_re.add_const 1)).mem_nhds (show a < x.re + 1 by unfold a; linarith),
      _, (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos Real.pi_pos ha)) 0).const_mul M, ?_⟩
    intro y hy t ht
    change a < y.re + 1 at hy
    change 0 < t at ht
    rw [he, norm_mul, kn, add_re, one_re]
    refine mul_le_mul (hb t ht) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hb t ht))
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_left hy.le Real.pi_pos.le)) ht.le
  have h := hd.comp (f := fun s => s-1) (by fun_prop)
    (show MapsTo (fun s : ℂ => s-1) {s | 0 < s.re} Holomorphic.D by
      intro s hs
      simp only [Holomorphic.D, mem_ofPred_eq, sub_re, one_re] at *
      linarith)
  simpa only [Function.comp_def, he, sub_add_cancel] using! h

lemma linear {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * K s t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (t : ℂ) * K s t) = ((π:ℂ)*s)⁻¹ ^ 2 := by
  have hp := mul_pos Real.pi_pos hs
  have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-(π*s)*t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (by norm_num) (p := 1) zero_lt_one hp
  have hv : (∫ t in Ioi (0 : ℝ), t * Real.exp (-(π*s)*t)) = (π*s)⁻¹ ^ 2 := by
    simpa [Real.Gamma_two, one_div, show (2:ℝ)-1=1 by norm_num] using Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := 2) two_pos hp
  simp_rw [kr, ← Complex.ofReal_mul]
  exact ⟨hi.ofReal, by rw [integral_complex_ofReal, hv]; push_cast; rfl⟩

lemma expTerm {s c : ℝ} (hc : c < s) :
    IntegrableOn (K (↑(s-c))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), K (↑(s-c)) t) = ((π:ℂ)*(s-c))⁻¹ := by
  have hn := neg_lt_zero.mpr (mul_pos Real.pi_pos (sub_pos.mpr hc))
  unfold IntegrableOn
  rw [show K (↑(s-c)) = _ from funext (kr (s-c))]
  refine ⟨(integrableOn_exp_mul_Ioi hn 0).ofReal, ?_⟩
  rw [integral_complex_ofReal, integral_exp_mul_Ioi hn]
  simp [div_eq_mul_inv]

def model (a b c : ℝ) (s : ℂ) (R : ℝ → ℂ) :=
  (s-c) * (L R s + a * ((π:ℂ)*s)⁻¹ ^ 2) + b / (π:ℂ)

lemma decompose (hc : ContinuousOn R (Ioi 0)) (hb : ∀ t, 0 < t → ‖R t‖ ≤ M)
    (F : ℝ → ℂ) (a b c : ℝ) (hr : ∀ t, F t = R t + a*t + b * (Real.exp (π*c*t) : ℂ))
    {s : ℝ} (hs : 0 < s) (hcs : c < s) :
    ((s:ℂ)-c) * L F s = model a b c s R := by
  have he (t : ℝ) : F t * K s t =
      R t * K s t + (a:ℂ) * (t * K s t) + (b:ℂ) * K (↑(s-c)) t := by
    rw [hr, add_mul, add_mul, mul_assoc (a:ℂ), mul_assoc (b:ℂ), kr, kr,
      ← ofReal_mul (Real.exp _), ← Real.exp_add, show π*c*t + -(π*s)*t = -(π*(s-c))*t by ring]
  obtain ⟨il,el⟩ := linear hs
  obtain ⟨ie,ee⟩ := expTerm hcs
  have ir := intK hc hb hs
  unfold model L
  simp_rw [he]
  have hir : IntegrableOn (fun t => R t * K s t + (a:ℂ) * (t * K s t)) (Ioi 0) := ir.add (il.const_mul (a:ℂ))
  rw [integral_add hir (ie.const_mul (b:ℂ)),
    integral_add ir (il.const_mul (a:ℂ)), integral_const_mul, integral_const_mul, el, ee]
  have hn : (s:ℂ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcs.ne')
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

def S (s : ℂ) := 4 * sin (π * s / 2)^2

lemma continuation (hc : ContinuousOn R (Ioi 0)) (hb : ∀ t, 0 < t → ‖R t‖ ≤ M)
    (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | -1 < s.re}) (a b c : ℝ)
    (he : ∀ s : ℝ, 2 < s → ((s:ℂ)-c) * h s = S s * model a b c s R) :
    ∀ s : ℝ, 0 < s → ((s:ℂ)-c) * h s = S s * model a b c s R := by
  let D := {s : ℂ | 0 < s.re}
  have ho : IsOpen D := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun s : ℂ => (s-c) * h s) D :=
    (differentiableOn_id.sub_const _).mul (hh.mono (by intro s hs; exact lt_trans (by norm_num : (-1:ℝ) < 0) hs))
  have hr : DifferentiableOn ℂ (fun s : ℂ => S s * model a b c s R) D := by
    intro s hs
    have hn : s ≠ 0 := by intro e; simp [D,e] at hs
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hl := analytic hc hb s hs
    unfold S model
    fun_prop (disch := simp [hn,hp])
  intro s hs
  refine (hd.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (hr.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ D by simp [D]) ?_ (show 0 < (s:ℂ).re from hs)
  have ht : Tendsto ofReal (𝓝[>] 2) (𝓝[≠] (2:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using continuous_ofReal.continuousWithinAt (x := 2) (s := Ioi 2) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 2 < t)
      change (t : ℂ) ≠ 2
      exact_mod_cast ht.ne'
  intro hn
  obtain ⟨t, hlt, hne⟩ := (Eventually.and
    (self_mem_nhdsWithin (s := Ioi (2 : ℝ)) (a := 2)) (ht.eventually hn)).exists
  exact hne (he t hlt)

lemma lim (hc : ContinuousOn R (Ioi 0)) (hb : ∀ t, 0 < t → ‖R t‖ ≤ M)
    (a b c : ℝ) :
    Tendsto (fun s : ℝ => S s * model a b c s R) (𝓝[>] 0) (𝓝 (-(c:ℂ) * a)) := by
  let p (s : ℝ) := (π:ℂ)*s
  have ps (s : ℝ) (hs : 0 < s) : p s ≠ 0 := by
    unfold p; exact_mod_cast (mul_pos Real.pi_pos hs).ne'
  have hz : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) := by simpa [p] using hz.const_mul (π:ℂ)
  have ht : Tendsto (fun s => p s / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hp.div_const 2, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact div_ne_zero (ps s hs) two_ne_zero
  have hr : Tendsto (fun s : ℝ => (p s)^2 * L R s) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ => M * (π*s)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [norm_mul, norm_pow, show ‖p s‖ = π*s by
        unfold p; rw [← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]]
      refine (mul_le_mul_of_nonneg_left (bound hc hb hs) (sq_nonneg _)).trans ?_
      exact le_of_eq (by field_simp)
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto (fun s : ℝ => M * (π*s)) (𝓝 0) (𝓝 (M*(π*0))) from
          (show Continuous (fun s : ℝ => M * (π*s)) by fun_prop).continuousAt) (s := Ioi 0))
  have hl := ((Complex.tendsto_sin_div_nhdsNE_zero.comp ht).pow 2).mul
    (((hz.sub_const (c:ℂ)).mul (hr.add_const (a:ℂ))).add ((hp.pow 2).mul_const ((b:ℂ)/π)))
  simp only [one_pow, zero_sub, zero_add, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_mul, add_zero, one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  change (sin (p s/2) / (p s/2))^2 * (((s:ℂ)-c)*(p s^2*L R s+a) +
    p s^2*((b:ℂ)/π)) = 4 * sin (p s/2)^2 *
      (((s:ℂ)-c)*(L R s+a*(p s)⁻¹^2) + (b:ℂ)/π)
  have := ps s hs
  field_simp
  ring

/-- Remove the exponential pole before applying the identity theorem.
When its coefficient vanishes we use a harmless factor s+1, nonzero at zero
and everywhere on the positive real axis. -/
lemma extend (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h {s | -1 < s.re}) (a b : ℝ)
    (F : ℝ → ℂ) (hf : ContinuousOn F (Ioi 0))
    (hb : ∃ M : ℝ, ∀ t : ℝ, 0 < t → ‖F t - ↑(a*t + b*Real.exp (2*π*t) : ℝ)‖ ≤ M)
    (he : ∀ s : ℝ, 2 < s → h s = 4 * sin (π*(s:ℂ)/2)^2 *
      ∫ t in Ioi (0:ℝ), F t * cexp (-(π:ℂ)*s*t)) :
    h 0 = ↑a ∧ (b = 0 → ∀ s : ℝ, 0 < s → h s = 4 * sin (π*(s:ℂ)/2)^2 *
      ∫ t in Ioi (0:ℝ), F t * cexp (-(π:ℂ)*s*t)) := by
  let c : ℝ := if b = 0 then -1 else 2
  have hn : (c:ℂ) ≠ 0 := by unfold c; split <;> norm_num
  have hl : c ≤ 2 := by unfold c; split <;> norm_num
  let R (t : ℝ) := F t - ↑(a*t + b*Real.exp (2*π*t) : ℝ)
  obtain ⟨M,hM⟩ := hb
  have hm : ∀ t, 0 < t → ‖R t‖ ≤ M := hM
  have hc : ContinuousOn R (Ioi 0) := hf.sub (by fun_prop)
  have hr (t : ℝ) : F t = R t + a*t + b * (Real.exp (π*c*t) : ℂ) := by
    unfold c R
    by_cases h0 : b = 0
    · simp [h0]
    · simp only [ite_eq_right h0, mul_comm π (2:ℝ)]
      push_cast
      ring
  have ident : ∀ s : ℝ, 0 < s → ((s:ℂ)-c) * h s = S s * model a b c s R := by
    apply continuation hc hm
    · exact hh
    · intro s hs
      rw [← decompose hc hm F a b c hr (by linarith : 0 < s) (hl.trans_lt hs),
        he s hs, mul_left_comm]
      rfl
  constructor
  · have hz : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    have hh0 : ContinuousAt h 0 :=
      hh.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        (show (-1:ℝ) < (0:ℂ).re by simp))
    have ht := ((hz.sub_const (c:ℂ)).mul (hh0.tendsto.comp hz))
    rw [zero_sub] at ht
    apply mul_left_cancel₀ (neg_ne_zero.mpr hn)
    exact tendsto_nhds_unique (ht.congr' (eventually_mem_nhdsWithin.mono ident)) (lim hc hm a b c)
  · intro h0 s hs
    have hcs : c < s := by simp [c,h0]; linarith
    have eq := ident s hs
    rw [← decompose hc hm F a b c hr hs hcs, mul_left_comm (S s)] at eq
    exact mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hcs.ne' : (s:ℂ) ≠ c)) eq

end Arche.Lessons.Astra.GeoEight1.Laplace
