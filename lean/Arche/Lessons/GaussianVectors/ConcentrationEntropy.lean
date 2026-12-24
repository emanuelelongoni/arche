import Arche.Lessons.GaussianVectors.LogSobolev

/-!
Gaussian concentration by Herbst's argument: the logarithmic Sobolev inequality for
exponentials is a differential inequality for `K(λ) = ln E exp(λ f(Z)) / λ`.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped Gradient RealInnerProductSpace

namespace Arche.Lessons.GaussianVectors.ConcentrationEntropy

open SharedAnalysis

variable {n : ℕ}

/-- `H(λ) = E exp(λ f(Z))`. -/
noncomputable def H (f : E n → ℝ) (t : ℝ) : ℝ := ∫ x, rexp (t * f x) ∂(gauss n)

section
variable {f : E n → ℝ} {K L : ℝ}

lemma expInt (hf : Continuous f) (bf : ∀ x, |f x| ≤ K) (t : ℝ) :
    Integrable (fun x => rexp (t * f x)) (gauss n) := by
  refine (integrable_const (rexp (|t| * K))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (exp_nonneg _)]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]; gcongr; exact bf x

lemma Hpos (hf : Continuous f) (bf : ∀ x, |f x| ≤ K) (t : ℝ) : 0 < H f t :=
  integral_exp_pos (expInt hf bf t)

/-- All exponential means are finite, so `H` has the derivative `E(f(Z) exp(λ f(Z)))`. -/
lemma Hderiv (hf : Continuous f) (bf : ∀ x, |f x| ≤ K) (t : ℝ) :
    HasDerivAt (H f) (∫ x, f x * rexp (t * f x) ∂(gauss n)) t := by
  have ex : integrableExpSet f (gauss n) = univ := eq_univ_of_forall fun t => expInt hf bf t
  exact hasDerivAt_mgf (X := f) (μ := gauss n) (t := t) (by rw [ex]; simp)

/-- The logarithmic Sobolev inequality for `exp(λ f/2)`. -/
lemma herbst (hL : 0 < L) (hf : ContDiff ℝ 1 f) (bf : ∀ x, |f x| ≤ K) (h : Lip L f) (t : ℝ) :
    t * (∫ x, f x * rexp (t * f x) ∂(gauss n)) - H f t * Real.log (H f t)
      ≤ t^2 * L^2 / 2 * H f t := by
  have fc := hf.continuous
  let g : E n → ℝ := fun x => rexp (t * f x / 2)
  have g2 (x) : g x^2 = rexp (t * f x) := by
    simp only [g]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have gC : ContDiff ℝ 1 g := ((contDiff_const.mul hf).div_const 2).exp
  have gr (x) : ∇ g x = (g x * (t/2)) • ∇ f x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt g _ x :=
      (((((hf.differentiable one_ne_zero) x).hasFDerivAt.const_mul t).mul_const (2⁻¹:ℝ))).exp
    refine h1.congr_fderiv ?_
    rw [map_smul, toDual_gradient]
    simp only [g, div_eq_mul_inv]; module
  have gn (x) : ‖∇ g x‖^2 = t^2/4 * (‖∇ f x‖^2 * rexp (t * f x)) := by
    rw [gr, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, g2]; ring
  have gl (x) : ‖∇ g x‖^2 ≤ t^2/4 * (L^2 * rexp (t * f x)) := by
    rw [gn]
    have := h.grad hL x
    gcongr
  have ie := expInt hf.continuous bf t
  have i2 : Integrable (fun x => g x^2) (gauss n) := by simp_rw [g2]; exact ie
  have ib : Integrable (fun x => t^2/4 * (L^2 * rexp (t * f x))) (gauss n) :=
    (ie.const_mul _).const_mul _
  have ig : Integrable (fun x => ‖∇ g x‖^2) (gauss n) :=
    ib.mono' ((gradCont gC).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact gl x)
  have key := (((LogSobolev.logSobolev (HasLaw.id (μ := gauss n))).1 g gC i2).1 ig).2
  simp only [id, g2, Real.log_exp] at key
  have e1 : ∫ x, rexp (t * f x) * (t * f x) ∂(gauss n)
      = t * ∫ x, f x * rexp (t * f x) ∂(gauss n) := by
    rw [← integral_const_mul]; congr with x; ring
  have e2 : ∫ x, ‖∇ g x‖^2 ∂(gauss n) ≤ t^2/4 * (L^2 * H f t) := by
    refine (integral_mono ig ib gl).trans_eq ?_
    rw [integral_const_mul, integral_const_mul, H]
  rw [e1] at key
  change t * _ - H f t * Real.log (H f t) ≤ _ at key
  linarith

/-- Step 1 for `λ > 0`: `K(λ) = ln H(λ) / λ` grows at most with speed `L²/2` and tends to
`E f(Z)` for `λ → 0`. -/
lemma positive (hL : 0 < L) (hf : ContDiff ℝ 1 f) (bf : ∀ x, |f x| ≤ K) (h : Lip L f) {t : ℝ}
    (ht : 0 < t) : Bound L t f := by
  have fc := hf.continuous
  have Hp := Hpos fc bf
  have Hd := Hderiv fc bf
  let k : ℝ → ℝ := fun s => Real.log (H f s) / s
  let H' : ℝ → ℝ := fun s => ∫ x, f x * rexp (s * f x) ∂(gauss n)
  have kd {s : ℝ} (hs : 0 < s) : HasDerivAt (fun s => k s - s * (L^2/2))
      ((s * H' s - H f s * Real.log (H f s)) / (s^2 * H f s) - L^2/2) s := by
    have d := ((Hd s).log (Hp s).ne').div (hasDerivAt_id s) hs.ne'
    refine (d.sub ((hasDerivAt_id s).mul_const (L^2/2))).congr_deriv ?_
    have := (Hp s).ne'
    simp only [id, H']
    generalize ∫ x, f x * rexp (s * f x) ∂(gauss n) = I
    field_simp
  have anti : AntitoneOn (fun s => k s - s * (L^2/2)) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs => (kd hs).continuousAt.continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ioi] at hs
      exact (kd hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hs
      have hs : 0 < s := hs
      rw [(kd hs).deriv, sub_nonpos, div_le_iff₀ (mul_pos (pow_pos hs 2) (Hp s))]
      have := herbst hL hf bf h s
      simp only [H']; linarith
  -- the limit of `K` at `0`
  have H0 : H f 0 = 1 := by simp [H]
  have lim : Tendsto (fun s => k s - s * (L^2/2)) (𝓝[>] 0) (𝓝 (∫ x, f x ∂(gauss n))) := by
    have d := (Hd 0).log (Hp 0).ne'
    have t1 := d.tendsto_slope_zero_right
    have t2 : Tendsto (fun s : ℝ => s * (L^2/2)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ => s * (L^2/2) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have t3 := t1.sub t2
    simp only [zero_add, H0, Real.log_one, sub_zero, smul_eq_mul, zero_mul, Real.exp_zero,
      mul_one, div_one] at t3
    refine t3.congr fun s => ?_
    simp only [k]; ring
  have le : k t - t * (L^2/2) ≤ ∫ x, f x ∂(gauss n) := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact anti hs.1 ht hs.2.le
  unfold Bound
  have l2 : Real.log (H f t) ≤ t * ∫ x, f x ∂(gauss n) + t^2 * L^2 / 2 := by
    have : k t ≤ ∫ x, f x ∂(gauss n) + t * (L^2/2) := by linarith
    simp only [k] at this
    rw [div_le_iff₀ ht] at this
    linarith
  exact (Real.log_le_iff_le_exp (Hp t)).1 l2

end

/-- Step 1: smooth bounded functions and all real `λ`. -/
lemma smooth {L : ℝ} (hL : 0 < L) (t : ℝ) (f : E n → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∃ K, ∀ x, |f x| ≤ K) (h : Lip L f) : Bound L t f := by
  obtain ⟨K, bf⟩ := hb
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := positive (f := fun x => -f x) hL hf.neg (fun x => by rw [abs_neg]; exact bf x)
      (fun x y => by rw [← abs_neg]; simpa [neg_sub, add_comm, sub_eq_add_neg] using h x y)
      (neg_pos.2 ht)
    unfold Bound at this ⊢
    simpa [integral_neg] using this
  · simp [Bound]
  · exact positive hL hf bf h ht

/-- `prob.gaussian.concentration.proof-by-log-sobolev`. A Lipschitz function of a standard
Gaussian vector is integrable, and satisfies the bound (a) on its exponential mean for all real
`λ` and the tail bound (b) for all `r ≥ 0`. For a coordinate function and `L = 1` there is
equality in (a), so the constant `1/2` in the exponent is the best one. -/
theorem concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E n} (hZ : HasLaw Z (gauss n) P) :
    (∀ (L : ℝ), 0 < L → ∀ f : E n → ℝ, (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
      Integrable (fun ω => f (Z ω)) P ∧
      (∀ t : ℝ, Integrable (fun ω => rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P))) P ∧
        ∫ ω, rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P)) ∂P ≤ rexp (t^2 * L^2 / 2)) ∧
      ∀ r : ℝ, 0 ≤ r →
        P.real {ω | r ≤ f (Z ω) - ∫ ω, f (Z ω) ∂P} ≤ rexp (-r^2 / (2 * L^2))) ∧
    ∀ i : Fin n, (∀ x y : E n, |x i - y i| ≤ 1 * ‖x - y‖) ∧
      (∀ t : ℝ, ∫ ω, rexp (t * (Z ω i - ∫ ω, Z ω i ∂P)) ∂P = rexp (t^2 * 1^2 / 2)) ∧
      ∀ c : ℝ, (∀ f : E n → ℝ, (∀ x y, |f x - f y| ≤ 1 * ‖x - y‖) → ∀ t : ℝ,
        ∫ ω, rexp (t * (f (Z ω) - ∫ ω, f (Z ω) ∂P)) ∂P ≤ rexp (c * t^2 * 1^2)) → 1/2 ≤ c :=
  ⟨fun _ hL _ h => conclude hL hZ h fun t => fromBounded hL
    (fun _ _ bf h => fromSmooth hL (smooth hL t) bf h) h, fun i => exact hZ i⟩

end Arche.Lessons.GaussianVectors.ConcentrationEntropy
