import Arche.Lessons.Astra.NtOscillation3.Shared

namespace Arche.Lessons.Astra.NtOscillation3.Taylor
noncomputable section
open Shared Complex Set MeasureTheory Filter Topology

variable {f : ℝ → ℝ} {a : ℝ}

/-- The extra factor from differentiating the Mellin kernel. -/
def D (f : ℝ → ℝ) (x : ℝ) := -Real.log x * f x

lemma norm_kernel (f : ℝ → ℝ) (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖kernel f s x‖ = |f x| * x^(-s.re-1) := by
  rw [kernel,norm_mul,norm_real,Real.norm_eq_abs,norm_cpow_eq_rpow_re_of_pos
    (zero_lt_one.trans hx),sub_re,neg_re,one_re]

lemma derivative_conv (hc : ∀ s : ℂ, a < s.re → Conv f s) (s : ℂ) (hs : a < s.re) :
    Conv (D f) s := by
  obtain ⟨m,hm,ms⟩ := exists_between hs
  have int : IntegrableOn (kernel f m) (Ioi 1) := hc m hm
  have meas : AEStronglyMeasurable (kernel (D f) s) (volume.restrict (Ioi 1)) := by
    have e : kernel (D f) s = fun x => (-↑(Real.log x)) * kernel f s x := by
      ext1 x
      simp only [kernel,D,ofReal_mul,ofReal_neg,mul_assoc]
    rw [e]
    exact AEStronglyMeasurable.mul (by fun_prop)
      (show IntegrableOn (kernel f s) (Ioi 1) volume from hc s hs).aestronglyMeasurable
  refine (int.norm.div_const (s.re-m)).mono' meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have xp : 0 < x := zero_lt_one.trans hx
  rw [norm_kernel _ _ hx,norm_kernel _ _ hx,D,abs_mul,abs_neg,
    abs_of_nonneg (Real.log_nonneg (le_of_lt hx)),ofReal_re]
  calc
    _ ≤ x^(s.re-m) / (s.re-m) * |f x| * x^(-s.re-1) := by
      gcongr
      exact Real.log_le_rpow_div xp.le (sub_pos.mpr ms)
    _ = _ := by
      rw [show -m-1 = (s.re-m) + (-s.re-1) by ring,Real.rpow_add xp]
      ring

lemma derivG (hc : ∀ s : ℂ, a < s.re → Conv f s) (s : ℂ) (hs : a < s.re) :
    HasDerivAt (G f) (G (D f) s) s := by
  obtain ⟨m,hm,ms⟩ := exists_between hs
  have nb : {z : ℂ | m < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds ms
  have int (z : ℂ) (hz : a < z.re) : IntegrableOn (kernel f z) (Ioi 1) := hc z hz
  have diff (z : ℂ) (hz : a < z.re) : IntegrableOn (kernel (D f) z) (Ioi 1) :=
    derivative_conv hc z hz
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1:ℝ))) (F := kernel f) (F' := kernel (D f))
    (bound := fun x => ‖kernel (D f) m x‖) nb ?_ (int s hs)
    (diff s hs).aestronglyMeasurable ?_ (diff m hm).norm ?_).2
  · filter_upwards [nb] with z hz using (int z (hm.trans hz)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z hz
    rw [norm_kernel _ _ hx,norm_kernel _ _ hx,ofReal_re]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) ?_)
      (abs_nonneg _)
    change m < z.re at hz
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro z _
    have xp : 0 < x := zero_lt_one.trans hx
    have d := ((((hasDerivAt_id' z).neg.sub_const 1).const_cpow
      (c := (x : ℂ)) (.inl (ofReal_ne_zero.mpr xp.ne'))).const_mul ((f x : ℂ)))
    convert d using 1
    · rfl
    simp only [kernel,D,ofReal_mul,ofReal_neg,ofReal_log xp.le,Pi.neg_apply]
    ring

theorem analytic (hc : ∀ s : ℂ, a < s.re → Conv f s) :
    AnalyticOnNhd ℂ (G f) {s | a < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
  exact fun s hs => (derivG hc s hs).differentiableAt.differentiableWithinAt

lemma higher (hc : ∀ s : ℂ, a < s.re → Conv f s) {F : ℂ → ℂ} {b : ℝ}
    (hab : a < b) (he : F =ᶠ[𝓝 (b:ℂ)] G f) (n : ℕ) :
    (∀ s : ℂ, a < s.re → Conv (D^[n] f) s) ∧
    iteratedDeriv n F =ᶠ[𝓝 (b:ℂ)] G (D^[n] f) := by
  induction n with
  | zero => simpa using And.intro hc he
  | succ n ih =>
    rw [Function.iterate_succ_apply',iteratedDeriv_succ]
    refine ⟨derivative_conv ih.1, ih.2.deriv.trans ?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (b:ℂ) ∈ {s : ℂ | a < s.re} from hab)] with s hs using (derivG ih.1 s hs).deriv

/-- Tonelli in the form needed here: for terms whose norm is their real
part, summability of the integrated complex terms suffices. -/
lemma interchange {μ : Measure ℝ} {w : ℕ → ℝ → ℂ}
    (hi : ∀ n, Integrable (w n) μ)
    (hp : ∀ n, ∀ᵐ x ∂μ, ‖w n x‖ = (w n x).re)
    (hs : Summable (fun n => ∫ x, w n x ∂μ)) :
    Integrable (fun x => ∑' n, w n x) μ := by
  have sm : Summable (fun n => ∫ x, ‖w n x‖ ∂μ) := by
    refine (hasSum_re hs.hasSum).summable.congr fun n => ?_
    exact (integral_re (hi n)).symm.trans (integral_congr_ae ((hp n).mono fun _ e => e.symm))
  refine ⟨AEStronglyMeasurable.tsum (fun n => (hi n).aestronglyMeasurable),?_⟩
  refine lt_of_le_of_lt (lintegral_mono (fun x => eNorm_tsum_le_tsum_eNorm)) ?_
  rw [lintegral_tsum (fun n => (hi n).aestronglyMeasurable.aemeasurable.eNorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) sm]
  exact ENNReal.ofReal_lt_top

def w (f : ℝ → ℝ) (b t : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (↑n.factorial:ℂ)⁻¹ * (((↑(b-t:ℝ):ℂ)-b)^n * kernel (D^[n] f) b x)

lemma term (b t : ℝ) (n : ℕ) (x : ℝ) :
    w f b t n x = kernel f b x * ((↑(t * Real.log x):ℂ)^n / n.factorial) := by
  have e : (D^[n] f) x = (-Real.log x)^n * f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',D,ih,pow_succ]; ring
  unfold w kernel
  rw [e]
  push_cast
  ring_nf
  rw [Nat.mul_comm n 2,pow_mul]
  norm_num

lemma pos (hf : ∀ x ∈ Ioi (1:ℝ), 0 ≤ f x) {b t : ℝ} (ht : 0 < t)
    (n : ℕ) {x : ℝ} (hx : 1 < x) : ‖w f b t n x‖ = (w f b t n x).re := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have h : 0 ≤ f x * x^(-b-1) * ((t * Real.log x)^n / n.factorial) := by
    have := hf x hx
    have := Real.log_nonneg hx.le
    positivity
  have e : w f b t n x = ↑(f x * x^(-b-1) * ((t * Real.log x)^n / n.factorial)) := by
    rw [term,kernel,ofReal_mul,ofReal_mul,ofReal_mul,ofReal_cpow hx0.le]
    push_cast
    rfl
  rw [e,Complex.norm_of_nonneg h,ofReal_re]

lemma exp_sum (b t : ℝ) {x : ℝ} (hx : 1 < x) :
    ∑' n, w f b t n x = kernel f (↑(b-t:ℝ)) x := by
  have xp : 0 < x := zero_lt_one.trans hx
  have ne : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr xp.ne'
  simp_rw [term]
  rw [tsum_mul_left,(NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
    ← exp_eq_exp_ℂ,kernel,kernel,cpow_def_of_ne_zero ne,cpow_def_of_ne_zero ne,
    mul_assoc,← exp_add,← ofReal_log xp.le]
  push_cast
  ring_nf

/-- The nonnegative Taylor terms propagate convergence to the left through
the full radius of the disk of holomorphy. -/
theorem extend (hf : ∀ x ∈ Ioi (1:ℝ), 0 ≤ f x) {F : ℂ → ℂ} {a b r t : ℝ}
    (hab : a < b) (ht : 0 < t) (hr : t < r)
    (hc : ∀ s : ℂ, a < s.re → Conv f s)
    (he : F =ᶠ[𝓝 (b:ℂ)] G f) (hd : DifferentiableOn ℂ F (Metric.ball (b:ℂ) r)) :
    Conv f ((b-t : ℝ) : ℂ) := by
  have int (n : ℕ) : IntegrableOn (w f b t n) (Ioi 1) := by
    have d : IntegrableOn (kernel (D^[n] f) b) (Ioi 1) := (higher hc hab he n).1 b hab
    exact (d.const_mul _).const_mul _
  have mem : ((b-t:ℝ):ℂ) ∈ Metric.ball (b:ℂ) r := by
    rw [Metric.mem_ball,dist_eq,← ofReal_sub,norm_real,Real.norm_eq_abs]
    simpa [abs_of_pos ht] using hr
  have total : Summable (fun n => ∫ x in Ioi (1:ℝ), w f b t n x) := by
    refine (hasSum_taylorSeries_on_ball hd mem).summable.congr fun n => ?_
    rw [(higher hc hab he n).2.eq_of_nhds]
    simp only [G,w,integral_const_mul,smul_eq_mul]
  have ok := interchange int
    (fun n => (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => pos hf ht n hx) total
  exact ok.congr ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => exp_sum b t hx)

end
end Arche.Lessons.Astra.NtOscillation3.Taylor
