import Mathlib

namespace Arche.Lessons.Astra.NtOscillation1.Landau

open MeasureTheory Set Filter Topology Complex
noncomputable section

def kernel (g : ℝ → ℝ) (z : ℂ) (u : ℝ) := (g u : ℂ) * Complex.exp (-z * u)
def laplace (g : ℝ → ℝ) (z : ℂ) := ∫ u in Ici (0:ℝ), kernel g z u

private def term (g : ℝ → ℝ) (k : ℕ) (z : ℂ) (u : ℝ) :=
  (-(u:ℂ))^k * kernel g z u

private def sum (μ : Measure ℝ) (g : ℝ → ℝ) (k : ℕ) (z : ℂ) :=
  ∫ u, term g k z u ∂μ

variable {μ : Measure ℝ} {g : ℝ → ℝ} {b c : ℝ}

private lemma size (g : ℝ → ℝ) (k : ℕ) (z : ℂ) (u : ℝ) (hu : 0 ≤ u) :
    ‖term g k z u‖ = u^k * (|g u| * Real.exp (-z.re*u)) := by
  simp [term,kernel,Complex.norm_exp, abs_of_nonneg hu]

private lemma meas {z : ℂ} (h : Integrable (kernel g z) μ) (k : ℕ) (w : ℂ) :
    AEStronglyMeasurable (term g k w) μ := by
  have hg : AEStronglyMeasurable (fun u => (g u : ℂ)) μ := by
    have eq : (fun u => (g u : ℂ)) = fun u => kernel g z u * exp (z * u) := by
      funext u
      simp [kernel, mul_assoc, ← exp_add]
    rw [eq]
    exact h.1.mul (by fun_prop)
  unfold term kernel
  exact AEStronglyMeasurable.mul (by fun_prop) (hg.mul (by fun_prop))

private lemma moments (pos : ∀ᵐ u ∂μ, 0 ≤ u) (h : Integrable (kernel g b) μ)
    (k : ℕ) (z : ℂ) (hz : b < z.re) : Integrable (term g k z) μ := by
  let d := z.re - b
  have hd : 0 < d := sub_pos.mpr hz
  refine (h.norm.const_mul ((k.factorial:ℝ)/d^k)).mono' (meas h k z) ?_
  filter_upwards [pos] with u hu
  rw [size _ _ _ _ hu]
  have he : u^k ≤ ((k.factorial:ℝ)/d^k) * Real.exp (d*u) := by
    have H := Real.pow_div_factorial_le_exp (d*u) (mul_nonneg hd.le hu) k
    rw [mul_pow] at H
    field_simp at H ⊢
    nlinarith
  calc
    _ ≤ ((k.factorial:ℝ)/d^k) * Real.exp (d*u) * (|g u| * Real.exp (-z.re*u)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by
      simp only [kernel,norm_mul,norm_real,Real.norm_eq_abs,norm_exp,mul_re,neg_re,ofReal_re,
        ofReal_im,mul_zero,sub_zero]
      rw [show -b*u = d*u + -z.re*u by unfold d; ring,Real.exp_add]
      ring

private lemma diff (pos : ∀ᵐ u ∂μ, 0 ≤ u) (h : Integrable (kernel g b) μ)
    (k : ℕ) (z : ℂ) (hz : b < z.re) :
    HasDerivAt (sum μ g k) (sum μ g (k+1) z) z := by
  obtain ⟨d,hd,hz'⟩ := exists_between hz
  have hd' : b < (d:ℂ).re := hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := term g k) (F' := term g (k+1)) (μ := μ)
    (s := {w : ℂ | d < w.re}) (x₀ := z)
    ((isOpen_lt continuous_const continuous_re).mem_nhds hz')
    (.of_forall (meas h k)) (moments pos h k z hz) (meas h (k+1) z)
    (by
      filter_upwards [pos] with u hu
      intro w hw
      change d < w.re at hw
      rw [size _ _ _ _ hu,size _ _ _ _ hu,ofReal_re]
      gcongr)
    (moments pos h (k+1) d hd').norm
    (by
      filter_upwards with u
      intro w _
      have e := (((hasDerivAt_id' w).neg.mul_const (u:ℂ)).cexp.const_mul
        (g u:ℂ)).const_mul ((-(u:ℂ))^k)
      convert e using 1
      · rfl
      unfold term kernel
      simp only [pow_succ,Pi.neg_apply]
      ring)).2
private lemma evaluate (pos : ∀ᵐ u ∂μ, 0 ≤ u) (h : Integrable (kernel g b) μ)
    (k : ℕ) (z : ℂ) (hz : b < z.re) :
    iteratedDeriv k (sum μ g 0) z = sum μ g k z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have eq : iteratedDeriv k (sum μ g 0) =ᶠ[𝓝 z] sum μ g k := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show z ∈ {w : ℂ | b < w.re} from hz)] with w hw using ih w hw
    rw [eq.deriv_eq, (diff pos h k z hz).deriv]

private lemma realNear {x : ℝ} {F H : ℂ → ℂ} (a : AnalyticAt ℂ F x)
    (d : AnalyticAt ℂ H x) (e : ∀ᶠ y : ℝ in 𝓝 x, F y = H y) :
    F =ᶠ[𝓝 (x : ℂ)] H := by
  have t : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[≠] x) (𝓝[≠] (x:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
      by simp only [mem_compl_iff,mem_singleton_iff,ofReal_inj]; exact self_mem_nhdsWithin⟩
  exact (a.frequently_eq_iff_eventually_eq d).mp
    (t.frequently (e.filter_mono nhdsWithin_le_nhds).frequently)

private lemma reExpand {r a : ℝ} (g : ℝ → ℝ) (u : ℝ) :
    HasSum (fun k : ℕ => ((r*u)^k / k.factorial) * (g u * Real.exp (-a*u)))
      (g u * Real.exp (-(a-r)*u)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r*u)).mul_right (g u * Real.exp (-a*u))
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  rw [show -(a-r)*u = r*u + -a*u by ring, Real.exp_add]; ring


private lemma positiveSum {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hi : ∀ k, Integrable (F k) μ) (hp : ∀ᵐ u ∂μ, ∀ k, 0 ≤ F k u)
    (hs : ∀ u, HasSum (fun k => F k u) (f u))
    (h : Summable (fun k => ∫ u, F k u ∂μ)) : Integrable f μ := by
  have hm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae (f := fun n u => ∑ k ∈ Finset.range n, F k u)
      (u := atTop) (fun n => (integrable_finsetSum _ (fun k _ => hi k)).1)
      (.of_forall fun u => (hs u).tendsto_sum_nat)
  refine ⟨hm, ?_⟩
  have hn (k) : 0 ≤ᵐ[μ] F k := hp.mono (fun u hu => hu k)
  have e : (fun u => ‖f u‖ₑ) =ᵐ[μ] fun u => ∑' k, ENNReal.ofReal (F k u) := by
    filter_upwards [hp] with u hu
    have hfu := (hs u).nonneg hu
    rw [Real.eNorm_eq_ofReal hfu,
      ← ENNReal.ofReal_tsum_of_nonneg hu (hs u).summable, (hs u).tsum_eq]
  rw [hasFiniteIntegral_iff_eNorm,lintegral_congr_ae e,
    lintegral_tsum (fun k => (hi k).1.aemeasurable.ennreal_ofReal)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg_of_ae (hn k)) h]
  exact ENNReal.ofReal_lt_top

private lemma kernel_cast (g : ℝ → ℝ) (a u : ℝ) :
    kernel g a u = ↑(g u * Real.exp (-a*u)) := by
  simp [kernel, ofReal_exp]

private lemma jump {H : ℂ → ℂ} {a r R : ℝ}
    (pos : ∀ᵐ u ∂μ, 0 ≤ u) (hg : ∀ᵐ u ∂μ, 0 ≤ g u)
    (h : Integrable (kernel g b) μ) (ha : b < a) (hr : 0 < r) (hrR : r < R)
    (hH : DifferentiableOn ℂ H (Metric.ball (a:ℂ) R))
    (e : H =ᶠ[𝓝 (a:ℂ)] sum μ g 0) :
    Integrable (kernel g (a-r : ℝ)) μ := by
  have hm : (↑(a-r) : ℂ) ∈ Metric.ball (a:ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  have tay := hasSum_re (hasSum_taylorSeries_on_ball hH hm)
  let F := fun (k : ℕ) (u : ℝ) => (r*u)^k / k.factorial * (g u * Real.exp (-a*u))
  let T := fun k : ℕ => ((k.factorial:ℂ)⁻¹ * ((↑(a-r):ℂ) - ↑a)^k)
  have key (k : ℕ) : (fun u => T k * term g k a u) = fun u => (F k u : ℂ) := by
    funext u
    unfold T term F
    rw [kernel_cast]
    push_cast
    rw [show (a:ℂ) - r - a = -(r:ℂ) by ring, neg_pow, neg_pow, mul_pow]
    ring_nf
    simp
  have hi (k : ℕ) : Integrable (F k) μ := by
    have hi := (moments pos h k a ha).const_mul (T k)
    rw [key] at hi
    exact hi.re
  have hs : Summable (fun k => ∫ u, F k u ∂μ) := by
    refine tay.summable.congr fun k => ?_
    rw [e.iteratedDeriv_eq k, evaluate pos h k a ha, smul_eq_mul,smul_eq_mul, ← mul_assoc]
    change (T k * (∫ u, term g k a u ∂μ)).re = _
    rw [← integral_const_mul, key, integral_complex_ofReal, ofReal_re]
  have hn : ∀ᵐ u ∂μ, ∀ k, 0 ≤ F k u := by
    filter_upwards [pos,hg] with u hu hgu
    intro k
    unfold F
    positivity
  have result := positiveSum hi hn (reExpand (r:=r) (a:=a) g) hs
  simpa only [show kernel g (a-r:ℝ) = _ from funext (kernel_cast g (a-r))] using!
    (result.ofReal (𝕜 := ℂ))


private lemma base (g : ℝ → ℝ) (μ : Measure ℝ) (z : ℂ) :
    sum μ g 0 z = ∫ u, kernel g z u ∂μ := by simp [sum,term]

private lemma farther (pos : ∀ᵐ u ∂μ, 0 ≤ u) (h : Integrable (kernel g b) μ)
    (z : ℂ) (hz : b < z.re) : Integrable (kernel g z) μ := by
  have h0 := moments pos h 0 z hz
  unfold term at h0
  simpa using h0

private lemma analytic (pos : ∀ᵐ u ∂μ, 0 ≤ u)
    (hc : ∀ a : ℝ, c < a → Integrable (kernel g a) μ) :
    AnalyticOnNhd ℂ (sum μ g 0) {z : ℂ | c < z.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
  intro z hz
  obtain ⟨d,hd,hz'⟩ := exists_between (show c < z.re from hz)
  exact (diff pos (hc d hd) 0 z hz').differentiableAt.differentiableWithinAt

private theorem extend {σ₀ σ₁ : ℝ} {U : Set ℂ} {H : ℂ → ℂ}
    (pos : ∀ᵐ u ∂μ, 0 ≤ u) (hg : ∀ᵐ u ∂μ, 0 ≤ g u)
    (init : ∀ a : ℝ, σ₁ < a → Integrable (kernel g a) μ)
    (ho : IsOpen U) (hu : ∀ a : ℝ, σ₀ < a → (a:ℂ) ∈ U)
    (hh : DifferentiableOn ℂ H U)
    (he : ∀ a : ℝ, σ₁ < a → H a = ∫ u, kernel g a u ∂μ)
    (x : ℝ) (hx : σ₀ < x) : Integrable (kernel g x) μ := by
  by_contra bad
  let S := {a : ℝ | Integrable (kernel g a) μ}
  have ne : S.Nonempty := ⟨σ₁+1,init _ (by linarith)⟩
  have lb : x ∈ lowerBounds S :=
    fun b hb => not_lt.mp (fun h => bad (farther pos hb x h))
  let c := sInf S
  have bounded : BddBelow S := ⟨x,lb⟩
  have hc : σ₀ < c := hx.trans_le (le_csInf ne lb)
  have good (y : ℝ) (hy : c < y) : Integrable (kernel g y) μ := by
    obtain ⟨b,hb,hby⟩ := exists_lt_of_csInf_lt ne hy
    exact farther pos (show Integrable (kernel g b) μ from hb) y hby
  let I := (fun t : ℝ => (t:ℂ)) '' Ioi c
  have A : AnalyticOnNhd ℂ H I := (hh.analyticOnNhd ho).mono (by
    rintro _ ⟨t,ht,rfl⟩; exact hu _ (hc.trans ht))
  have B : AnalyticOnNhd ℂ (sum μ g 0) I := (analytic pos good).mono (by
    rintro _ ⟨t,ht,rfl⟩; exact ht)
  let w := max c σ₁ + 1
  have hw : (w:ℂ) ∈ I := ⟨w,show c < w by unfold w; linarith [le_max_left c σ₁],rfl⟩
  have near : H =ᶠ[𝓝 (w:ℂ)] sum μ g 0 := by
    apply realNear (A _ hw) (B _ hw)
    have hw' : σ₁ < w := by unfold w; linarith [le_max_right c σ₁]
    filter_upwards [lt_mem_nhds hw'] with y hy
    rw [base,he y hy]
  have ray := A.eqOn_of_preconnected_of_eventuallyEq B
    (isPreconnected_Ioi.image _ continuous_ofReal.continuousOn) hw near
  obtain ⟨d,hd,hdU⟩ := Metric.isOpen_iff.mp ho _ (hu _ hc)
  let r := d / 5
  have hr : 0 < r := by unfold r; positivity
  let a := c+r
  have ha : c < a := by unfold a; linarith
  have ha' : (a:ℂ) ∈ I := ⟨a,ha,rfl⟩
  have localEq : H =ᶠ[𝓝 (a:ℂ)] sum μ g 0 := by
    apply realNear (A _ ha') (B _ ha')
    filter_upwards [lt_mem_nhds ha] with y hy using ray ⟨y,hy,rfl⟩
  have disk : Metric.ball (a:ℂ) (3*r) ⊆ U := by
    intro z hz
    apply hdU
    have d1 : dist (a:ℂ) (c:ℂ) = r := by
      rw [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,show a-c = r by unfold a; ring,
          abs_of_pos hr]
    have := Metric.mem_ball.mp hz
    rw [Metric.mem_ball]
    linarith [dist_triangle z (a:ℂ) (c:ℂ),show d = 5*r by unfold r; ring]
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have crossed : a - 2*r ∈ S :=
    jump pos hg (good b hb) hba (by linarith : 0 < 2*r) (by linarith : 2*r < 3*r)
      (hh.mono disk) localEq
  have : c ≤ a - 2*r := csInf_le bounded crossed
  unfold a at this
  linarith

/-- Multiplication by another exponential on a bounded initial interval
preserves integrability. This also avoids imposing a separate local bound. -/
private lemma head {d : ℝ} {w : ℂ} (h : IntegrableOn (kernel g w) (Ico 0 d))
    (z : ℂ) : IntegrableOn (kernel g z) (Ico 0 d) := by
  let F := fun u : ℝ => exp ((w-z)*u)
  have hf : Continuous F := by unfold F; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := d)).exists_bound_of_continuousOn hf.continuousOn
  have eq : kernel g z = fun u => kernel g w u * F u := by
    funext u
    unfold F kernel
    rw [mul_assoc,← exp_add]
    ring_nf
  rw [eq]
  refine (h.norm.mul_const C).mono' (h.1.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC u (Ico_subset_Icc_self hu)) (norm_nonneg _)

/-- Landau's lemma for Lebesgue integrals. The initial absolute convergence
already ensures measurability and integrability on bounded intervals after
any change of the real exponential weight. -/
theorem certificate {σ₀ σ₁ : ℝ} {U : Set ℂ} {H : ℂ → ℂ} (g : ℝ → ℝ)
    (hg : ∀ᶠ u in atTop, 0 ≤ g u)
    (init : ∀ z : ℂ, σ₁ < z.re → IntegrableOn (kernel g z) (Ici 0))
    (ho : IsOpen U) (hu : ∀ a : ℝ, σ₀ < a → (a:ℂ) ∈ U)
    (hh : DifferentiableOn ℂ H U)
    (he : ∀ a : ℝ, σ₁ < a → H a = laplace g a) :
    (∀ z : ℂ, σ₀ < z.re → IntegrableOn (kernel g z) (Ici 0)) ∧
    DifferentiableOn ℂ (laplace g) {z : ℂ | σ₀ < z.re} := by
  obtain ⟨d,hd⟩ := eventually_atTop.1 (hg.and (eventually_ge_atTop 0))
  have hd0 := (hd d le_rfl).2
  let A := volume.restrict (Ico (0:ℝ) d)
  let B := volume.restrict (Ici d)
  have a0 : ∀ᵐ u ∂A, 0 ≤ u := (ae_restrict_mem measurableSet_Ico).mono (fun _ h => h.1)
  have b0 : ∀ᵐ u ∂B, 0 ≤ u := (ae_restrict_mem measurableSet_Ici).mono (fun u h => (hd u h).2)
  have bg : ∀ᵐ u ∂B, 0 ≤ g u := (ae_restrict_mem measurableSet_Ici).mono (fun u h => (hd u h).1)
  have early (z : ℂ) : Integrable (kernel g z) A :=
    head ((init (↑(σ₁+1):ℂ) (by simp)).mono_set (fun _ h => h.1)) z
  have late (a : ℝ) (ha : σ₁ < a) : Integrable (kernel g a) B :=
    (init a ha).mono_set (Ici_subset_Ici.mpr hd0)
  have whole (z : ℂ) (hz : Integrable (kernel g z) B) :
      laplace g z = sum A g 0 z + ∫ u, kernel g z u ∂B := by
    unfold laplace
    rw [← Ico_union_Ici_eq_Ici hd0, base]
    exact setIntegral_union (disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb)
      measurableSet_Ici (early z) hz
  have entire : Differentiable ℂ (sum A g 0) :=
    fun z => (diff a0 (early (↑(z.re-1):ℂ)) 0 z (by linarith)).differentiableAt
  have agree (a : ℝ) (ha : σ₁ < a) :
      (H - sum A g 0) a = ∫ u, kernel g a u ∂B := by
    rw [Pi.sub_apply,he a ha, whole a (late a ha),add_sub_cancel_left]
  have out (a : ℝ) (ha : σ₀ < a) : Integrable (kernel g a) B :=
    extend b0 bg late ho hu (hh.sub entire.differentiableOn) agree a ha
  have combined (a : ℝ) (ha : σ₀ < a) : IntegrableOn (kernel g a) (Ici 0) := by
    rw [← Ico_union_Ici_eq_Ici hd0]
    exact integrableOn_union.mpr ⟨early a,out a ha⟩
  have hpos : ∀ᵐ u ∂volume.restrict (Ici (0:ℝ)), 0 ≤ u := ae_restrict_mem measurableSet_Ici
  constructor
  · intro z hz
    obtain ⟨b,hb,hz'⟩ := exists_between hz
    exact farther hpos (combined b hb) z hz'
  · have eq : laplace g = sum (volume.restrict (Ici 0)) g 0 :=
      funext fun z => (base _ _ z).symm
    rw [eq]
    exact (analytic hpos combined).differentiableOn

/-- The first moment and the derivative of the Laplace transform. -/
theorem firstMoment {z : ℂ} (h : IntegrableOn (kernel g b) (Ici 0)) (hz : b < z.re) :
    IntegrableOn (kernel (fun u => u * g u) z) (Ici 0) ∧
    HasDerivAt (laplace g) (-laplace (fun u => u * g u) z) z := by
  let m := volume.restrict (Ici (0:ℝ))
  have pos : ∀ᵐ u ∂m, 0 ≤ u := ae_restrict_mem measurableSet_Ici
  have E : term g 1 z = fun u => -kernel (fun u => u * g u) z u := by
    funext u
    simp [term, kernel, mul_assoc]
  have hi := moments pos h 1 z hz
  have hd := diff pos h 0 z hz
  rw [E] at hi
  have ea : sum m g 0 = laplace g := funext (base g m)
  have eb : sum m g (0+1) z = -laplace (fun u => u * g u) z := by
    rw [sum, E, integral_neg]
    rfl
  rw [ea, eb] at hd
  exact ⟨integrable_neg_iff.mp hi, hd⟩

end
end Arche.Lessons.Astra.NtOscillation1.Landau
