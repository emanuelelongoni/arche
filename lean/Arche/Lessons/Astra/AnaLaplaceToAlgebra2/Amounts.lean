import Mathlib
namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra2.Amounts
open MeasureTheory Set Filter Real Topology
noncomputable section

def lap (f : ℝ → ℝ) (p : ℝ) := ∫ s in Ioi (0:ℝ), exp (-p*s) * f s
def Good (f : ℝ → ℝ) := ContinuousOn f (Ici 0) ∧ ∀ s ≥ 0, |f s| ≤ 1
def pull (f : ℝ → ℝ) (x : ℝ) := f (-log x)
def kernel (t x : ℝ) := if exp (-t) ≤ x then x⁻¹ else 0

lemma subst (w : ℝ → ℝ) (f : ℝ → ℝ) :
    (∫ x in Ioc (0:ℝ) 1, w x * pull f x) =
      ∫ s in Ioi (0:ℝ), exp (-s)*w (exp (-s))*f s := by
  have hi : (fun x : ℝ => exp (-x)) '' Ici 0 = Ioc 0 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
    · rintro ⟨hy,h⟩
      exact ⟨-log y, neg_nonneg.mpr (log_nonpos hy.le h), by simp only [neg_neg,exp_log hy]⟩
  rw [← hi, integral_image_eq_integral_abs_deriv_smul (f' := fun x => -exp (-x))
    measurableSet_Ici (fun x _ => by simpa using ((hasDerivAt_id' x).neg.exp).hasDerivWithinAt)
    (fun x _ y _ h => neg_injective (exp_injective h)), integral_Ici_eq_integral_Ioi]
  simp [abs_of_pos, exp_pos, pull, mul_assoc]

lemma amount (t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℝ) :
    (∫ x in Ioc (0:ℝ) 1, kernel t x * pull f x) = ∫ s in (0:ℝ)..t, f s := by
  rw [subst, intervalIntegral.integral_of_le ht, show Ioc (0:ℝ) t = Ioi 0 ∩ Iic t by rfl,
    ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp [kernel, Set.indicator, exp_le_exp, ite_mul, mul_ite, (exp_pos _).ne']

lemma moment (k : ℕ) (f : ℝ → ℝ) :
    (∫ x in Ioc (0:ℝ) 1, x^k * pull f x) = lap f (k+1) := by
  rw [subst (fun x => x^k)]
  unfold lap
  congr 1
  ext s
  rw [← exp_natCast_mul, ← exp_add, show -s + (k:ℝ)* -s = -(↑k+1)*s by ring]

lemma integ {f : ℝ → ℝ} (h : Good f) (P : Polynomial ℝ) :
    IntegrableOn (fun x => P.eval x * pull f x) (Ioc (0:ℝ) 1) := by
  have h1 : ContinuousOn (pull f) (Ioc (0:ℝ) 1) :=
    h.1.comp (((continuousOn_id (s := Ioc (0:ℝ) 1)).log fun x hx => hx.1.ne').neg)
      (fun x hx => neg_nonneg.mpr (log_nonpos hx.1.le hx.2))
  have h3 : IntegrableOn (fun x => P.eval x) (Ioc (0:ℝ) 1) :=
    (P.continuous.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have r := h3.bdd_mul (c := 1) (h1.aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]
        exact h.2 _ (neg_nonneg.mpr (log_nonpos hx.1.le hx.2)))
  simpa only [IntegrableOn, mul_comm] using r

lemma poly (f : ℕ → ℝ → ℝ) (h : ∀ n, Good (f n))
    (hl : ∀ k : ℕ, Tendsto (fun n => lap (f n) (k+1)) atTop (𝓝 0)) (P : Polynomial ℝ) :
    Tendsto (fun n => ∫ x in Ioc (0:ℝ) 1, P.eval x * pull (f n) x) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul, integral_add (integ (h _) p) (integ (h _) q)]
    simpa only [add_zero] using hp.add hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial, mul_assoc, integral_const_mul, moment]
    simpa using (hl k).const_mul a
/-- Approximate the truncated reciprocal first in L¹ by a continuous function,
then uniformly on the unit interval by a polynomial. -/
theorem approximate (t ε : ℝ) (_ht : 0 ≤ t) (he : 0 < ε) :
    ∃ P : Polynomial ℝ,
      (∫ x in Set.Ioc (0:ℝ) 1, |(if Real.exp (-t) ≤ x then x⁻¹ else 0) - P.eval x|) < ε ∧
      IntegrableOn (fun x => |(if Real.exp (-t) ≤ x then x⁻¹ else 0) - P.eval x|) (Set.Ioc (0:ℝ) 1) := by
  let f (x : ℝ) := if Real.exp (-t) ≤ x then x⁻¹ else 0
  have hf : Integrable f (volume.restrict (Ioc (0:ℝ) 1)) := by
    change IntegrableOn ((Ici (Real.exp (-t))).indicator (fun x : ℝ => x⁻¹)) (Ioc (0:ℝ) 1)
    rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc (Real.exp (-t)) 1) :=
      continuousOn_id.inv₀ (fun x hx => ((Real.exp_pos _).trans_le hx.1).ne')
    exact hc.integrableOn_Icc.mono_set (fun _ hx => ⟨hx.1, hx.2.2⟩)
  have hε : 0 < ε/3 := by positivity
  obtain ⟨g, -, hg, gc, gi⟩ := hf.exists_hasCompactSupport_integral_sub_le hε
  obtain ⟨P, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g gc.continuousOn (ε/3) hε
  have pi : IntegrableOn (fun x => P.eval x) (Ioc (0:ℝ) 1) :=
    (P.continuous.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have err : IntegrableOn (fun x => |f x - P.eval x|) (Ioc (0:ℝ) 1) := (hf.sub pi).abs
  have aux : IntegrableOn (fun x => ‖f x - g x‖) (Ioc (0:ℝ) 1) := (hf.sub gi).norm
  have ic : IntegrableOn (fun _ => ε/3) (Ioc (0:ℝ) 1) := integrableOn_const (by simp)
  refine ⟨P, ?_, err⟩
  calc
    _ ≤ ∫ x in Ioc (0:ℝ) 1, ‖f x - g x‖ + ε/3 := by
      apply setIntegral_mono_on err (aux.add ic) measurableSet_Ioc
      intro x hx
      rw [Pi.add_apply, Real.norm_eq_abs]
      have b := hp x (Ioc_subset_Icc_self hx)
      rw [abs_sub_comm] at b
      exact (abs_sub_le (f x) (g x) (P.eval x)).trans (add_le_add le_rfl b.le)
    _ < ε := by
      rw [integral_add aux ic, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul]
      linarith


theorem stability (f : ℕ → ℝ → ℝ) (h : ∀ n, Good (f n))
    (hl : ∀ k : ℕ, Tendsto (fun n => lap (f n) (k+1)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => ∫ s in (0:ℝ)..t, f n s) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨P, hp, hi⟩ := approximate t (ε/2) ht (by positivity)
  have hk : IntegrableOn (kernel t) (Ioc (0:ℝ) 1) := by
    change IntegrableOn ((Ici (exp (-t))).indicator (fun x : ℝ => x⁻¹)) (Ioc (0:ℝ) 1)
    rw [integrableOn_indicator_iff measurableSet_Ici.nullMeasurableSet]
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc (exp (-t)) 1) :=
      continuousOn_id.inv₀ (fun x hx => ((exp_pos _).trans_le hx.1).ne')
    exact hc.integrableOn_Icc.mono_set (fun _ hx => ⟨hx.1, hx.2.2⟩)
  filter_upwards [Metric.tendsto_nhds.mp (poly f h hl P) (ε/2) (by positivity)] with n hn
  have h1 : ContinuousOn (pull (f n)) (Ioc (0:ℝ) 1) :=
    (h n).1.comp (((continuousOn_id (s := Ioc (0:ℝ) 1)).log fun x hx => hx.1.ne').neg)
      (fun x hx => neg_nonneg.mpr (log_nonpos hx.1.le hx.2))
  have h2 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), ‖pull (f n) x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    exact (h n).2 _ (neg_nonneg.mpr (log_nonpos hx.1.le hx.2))
  have hg : IntegrableOn (fun x => kernel t x * pull (f n) x) (Ioc (0:ℝ) 1) := by
    simpa only [IntegrableOn, mul_comm] using hk.bdd_mul (h1.aestronglyMeasurable measurableSet_Ioc) h2
  rw [← amount t ht]
  refine lt_of_le_of_lt (dist_triangle _ (∫ x in Ioc (0:ℝ) 1, P.eval x * pull (f n) x) _) ?_
  refine (add_lt_add ?_ hn).trans_eq (add_halves ε)
  rw [dist_eq_norm, ← integral_sub hg (integ (h n) P)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hi ?_) hp
  filter_upwards [h2] with x hx
  rw [← sub_mul, norm_mul, Real.norm_eq_abs (kernel t x - P.eval x)]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

lemma integrable {f : ℝ → ℝ} (hf : Good f) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun s => exp (-p*s) * f s) (Ioi 0) := by
  have c : ContinuousOn (fun s => exp (-p*s) * f s) (Ioi 0) :=
    ContinuousOn.mul (by fun_prop) (hf.1.mono Ioi_subset_Ici_self)
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).mono'
    (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (hf.2 x (le_of_lt hx))

theorem exact_eq
    (stability : ∀ f : ℕ → ℝ → ℝ, (∀ n, Good (f n)) →
      (∀ k : ℕ, Tendsto (fun n => lap (f n) (k+1)) atTop (𝓝 0)) →
      ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => ∫ s in (0:ℝ)..t, f n s) atTop (𝓝 0))
    (f g : ℝ → ℝ) (hf : Good f) (hg : Good g)
    (he : ∀ k : ℕ, lap f (k+1) = lap g (k+1)) : EqOn f g (Ici 0) := by
  let h := fun s => (f s - g s) / 2
  have good : Good h := by
    refine ⟨(hf.1.sub hg.1).div_const 2, ?_⟩
    intro s hs
    unfold h
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_sub (f s) (g s), hf.2 s hs, hg.2 s hs]
  have hl (k : ℕ) : lap h (k+1) = 0 := by
    have p : 0 < (k:ℝ) + 1 := by positivity
    calc
      _ = (lap f (k+1) - lap g (k+1))/2 := by
        unfold lap h
        rw [← integral_sub (integrable hf p) (integrable hg p), ← integral_div]
        apply integral_congr_ae
        filter_upwards with s
        ring
      _ = 0 := by rw [he, sub_self, zero_div]
  have hz (t : ℝ) (ht : 0 ≤ t) : (∫ s in (0:ℝ)..t, h s) = 0 := by
    have l := stability (fun _ => h) (fun _ => good)
      (fun k => by simp only [hl]; exact tendsto_const_nhds) t ht
    exact tendsto_nhds_unique tendsto_const_nhds l
  intro x hx
  change 0 ≤ x at hx
  have hc : ContinuousOn h (Icc 0 (x+1)) := good.1.mono Icc_subset_Ici_self
  have m : x ∈ Icc 0 (x+1) := ⟨hx, by linarith⟩
  have : Fact (x ∈ Icc 0 (x+1)) := ⟨m⟩
  have hi : IntervalIntegrable h volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact good.1.mono Icc_subset_Ici_self
  have dh : HasDerivWithinAt (fun t => ∫ s in (0:ℝ)..t, h s) (h x) (Icc 0 (x+1)) x :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x m)
  have dz : HasDerivWithinAt (fun _ => (0:ℝ)) (h x) (Icc 0 (x+1)) x :=
    dh.congr_of_mem (fun t ht => (hz t ht.1).symm) m
  have ud := uniqueDiffOn_Icc (by linarith : 0 < x+1) x m
  have e : h x = 0 := (dz.derivWithin ud).symm.trans
    ((hasDerivWithinAt_const x (Icc 0 (x+1)) (0:ℝ)).derivWithin ud)
  unfold h at e
  linarith

def wave (n : ℕ) (t : ℝ) := Real.sin (n*t)

theorem transform (n : ℕ) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun s => Real.exp (-p*s) * wave n s) (Ioi (0:ℝ)) ∧
    lap (wave n) p = (n:ℝ)/(p^2+n^2) := by
  let a : ℂ := ⟨-p,n⟩
  have ha : a.re < 0 := neg_neg_of_pos hp
  have eq : (fun s => Real.exp (-p*s) * wave n s) =
      fun s : ℝ => (Complex.exp (a*s)).im := by
    ext s
    simp [wave, Complex.exp_im, a]
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  unfold lap
  rw [eq]
  refine ⟨hi.im, ?_⟩
  simp_rw [← RCLike.im_to_complex]
  rw [integral_im hi, integral_exp_mul_complex_Ioi ha, RCLike.im_to_complex]
  simp [a, div_eq_mul_inv, Complex.inv_im, Complex.normSq_apply, pow_two]

theorem ripple :
    (∀ n, Continuous (wave n) ∧ ∀ t, |wave n t| ≤ 1) ∧
    (∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 < p →
      IntegrableOn (fun s => Real.exp (-p*s) * wave n s) (Ioi (0:ℝ)) ∧
      lap (wave n) p = (n:ℝ)/(p^2+n^2) ∧ |lap (wave n) p| < 1/(n:ℝ)) ∧
    TendstoUniformlyOn (fun n => lap (wave n)) (fun _ => 0) atTop (Ioi (0:ℝ)) ∧
    0 < π/2 ∧ (∀ n : ℕ, Odd n → |wave n (π/2)| = 1) ∧
    (∀ b : ℝ, ¬ Tendsto (fun n => wave n (π/2)) atTop (𝓝 b)) := by
  have bound (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 0 < p) :
      |lap (wave n) p| < 1/(n:ℝ) := by
    rw [(transform n hp).2, abs_of_pos (by positivity)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hp]
  have odd (n : ℕ) (hn : Odd n) : |wave n (π/2)| = 1 := by
    obtain ⟨k,rfl⟩ := hn
    unfold wave
    push_cast
    rw [show (2*(k:ℝ)+1)*(π/2) = π/2 + k*π by ring, sin_add_nat_mul_pi, sin_pi_div_two]
    simp [abs_pow]
  refine ⟨fun n => ⟨by unfold wave; fun_prop, fun t => abs_sin_le_one _⟩,
    fun n hn p hp => ⟨(transform n hp).1, (transform n hp).2, bound n hn p hp⟩,
    ?_, by positivity, odd, ?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    have h : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds he)] with n hn hε
    intro p hp
    rw [Real.dist_eq, zero_sub, abs_neg]
    exact (bound n hn p hp).trans hε
  · intro b hb
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.abs.eventually
      (Metric.ball_mem_nhds |b| (by norm_num : (0:ℝ) < 1/3)))
    have e := hN (2*N) (by omega)
    have o := hN (2*N+1) (by omega)
    have even : wave (2*N) (π/2) = 0 := by
      unfold wave
      push_cast
      rw [show (2*(N:ℝ))*(π/2) = N*π by ring, sin_nat_mul_pi]
    rw [Real.dist_eq, even, abs_zero] at e
    rw [Real.dist_eq, odd _ ⟨N,rfl⟩] at o
    linarith [(abs_lt.mp e).1, (abs_lt.mp o).2]

theorem near :
    (∀ n, Continuous (wave n) ∧ ∀ t, |wave n t| ≤ 1) ∧
    (∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 < p →
      IntegrableOn (fun s => Real.exp (-p*s) * wave n s) (Ioi (0:ℝ)) ∧
      lap (wave n) p = (n:ℝ)/(p^2+n^2) ∧ |lap (wave n) p| < 1/(n:ℝ)) ∧
    TendstoUniformlyOn (fun n => lap (wave n)) (fun _ => 0) atTop (Ioi (0:ℝ)) ∧
    0 < π/2 ∧ (∀ n : ℕ, Odd n → |wave n (π/2)| = 1) ∧
    (∀ b : ℝ, ¬ Tendsto (fun n => wave n (π/2)) atTop (𝓝 b)) ∧
    (∀ f : ℕ → ℝ → ℝ, (∀ n, Good (f n)) →
      (∀ k : ℕ, Tendsto (fun n => lap (f n) (k+1)) atTop (𝓝 0)) →
      ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => ∫ s in (0:ℝ)..t, f n s) atTop (𝓝 0)) ∧
    (∀ f g : ℝ → ℝ, Good f → Good g →
      (∀ k : ℕ, lap f (k+1) = lap g (k+1)) → EqOn f g (Ici 0)) := by
  obtain ⟨a,b,c,d,e,f⟩ := ripple
  exact ⟨a,b,c,d,e,f,stability,exact_eq stability⟩

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra2.Amounts
