import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal NNReal Real
noncomputable section
namespace Arche.Lessons.SobolevSpaces.HilbertTransformKernel

/-! ### The integral of `sin y / y` -/

/-- `s(r)`, the integral of `sin y / y` from `0` to `r`. -/
def s (r : ℝ) : ℝ := ∫ y in (0:ℝ)..r, Real.sinc y

/-- The integral of `sin y * exp (-y u)` from `0` to `r`. -/
lemma sin_exp {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : ∫ y in Ioc 0 r, Real.sin y * Real.exp (-u * y) =
    (1 - Real.exp (-u * r) * (Real.cos r + u * Real.sin r)) / (1 + u ^ 2) := by
  have hu : 1 + u ^ 2 ≠ 0 := by positivity
  have d (y : ℝ) : HasDerivAt
      (fun y => -(Real.exp (-u * y) * (Real.cos y + u * Real.sin y)) / (1 + u ^ 2))
      (Real.sin y * Real.exp (-u * y)) y := by
    have e : HasDerivAt (fun y => Real.exp (-u * y)) (Real.exp (-u * y) * (-u * 1)) y :=
      ((hasDerivAt_id y).const_mul (-u)).exp
    have := ((e.mul ((Real.hasDerivAt_cos y).add ((Real.hasDerivAt_sin y).const_mul u))).neg).div_const
      (1 + u ^ 2)
    refine this.congr_deriv ?_
    simp only [Pi.add_apply]
    rw [div_eq_iff hu]; ring
  rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => d y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

/-- Step 1: from `1/y = ∫ exp (-y u) du` and Fubini's theorem. -/
lemma s_formula {r : ℝ} (hr : 0 < r) : s r = π / 2 -
    ∫ u in Ioi (0:ℝ), Real.exp (-r * u) * ((Real.cos r + u * Real.sin r) / (1 + u ^ 2)) := by
  let G : ℝ → ℝ → ℝ := fun y u => Real.sin y * Real.exp (-y * u)
  have inner (y : ℝ) (hy : 0 < y) (c : ℝ) :
      IntegrableOn (fun u => c * Real.exp (-y * u)) (Ioi 0) ∧
        ∫ u in Ioi (0:ℝ), c * Real.exp (-y * u) = c / y := by
    refine ⟨(integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0).const_mul c, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hy)]
    simp [div_eq_mul_inv]
  have sc (y : ℝ) (hy : 0 < y) : Real.sin y / y = Real.sinc y := (Real.sinc_of_ne_zero hy.ne').symm
  have ip : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have m : Measurable (Function.uncurry G) := by
      have : Continuous (Function.uncurry G) := by
        change Continuous fun z : ℝ × ℝ => Real.sin z.1 * Real.exp (-z.1 * z.2); fun_prop
      exact this.measurable
    rw [integrable_prod_iff m.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact (inner y hy.1 (Real.sin y)).1
    · have : IntegrableOn (fun y => |Real.sinc y|) (Ioc 0 r) :=
        (Real.continuous_sinc.abs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine this.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have : ∀ u, ‖Function.uncurry G (y, u)‖ = |Real.sin y| * Real.exp (-y * u) := fun u => by
        change ‖Real.sin y * Real.exp (-y * u)‖ = _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [this]
      rw [(inner y hy.1 _).2, ← sc y hy.1, abs_div, abs_of_pos hy.1]
  have i1 : IntegrableOn (fun u : ℝ => (1 + u ^ 2)⁻¹) (Ioi 0) := integrable_inv_one_add_sq.integrableOn
  have i2 : IntegrableOn (fun u : ℝ => Real.exp (-r * u) * ((Real.cos r + u * Real.sin r) / (1 + u ^ 2)))
      (Ioi 0) := by
    refine (i1.sub (ip.integral_prod_right)).congr ?_
    filter_upwards with u
    have := sin_exp hr.le u
    simp only [Pi.sub_apply]
    change (1 + u ^ 2)⁻¹ - ∫ y in Ioc 0 r, Real.sin y * Real.exp (-y * u) = _
    rw [show (fun y : ℝ => Real.sin y * Real.exp (-y * u)) = fun y => Real.sin y * Real.exp (-u * y) by
      ext y; ring_nf, this, show -r * u = -u * r by ring]
    field_simp; ring
  calc s r = ∫ y in Ioc 0 r, ∫ u in Ioi (0:ℝ), G y u := by
        rw [s, intervalIntegral.integral_of_le hr.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun y hy => by
          rw [← sc y hy.1]; exact (inner y hy.1 _).2.symm
    _ = ∫ u in Ioi (0:ℝ), ∫ y in Ioc 0 r, G y u := integral_integral_swap ip
    _ = ∫ u in Ioi (0:ℝ), ((1 + u ^ 2)⁻¹ -
          Real.exp (-r * u) * ((Real.cos r + u * Real.sin r) / (1 + u ^ 2))) := by
        congr 1; ext u
        have := sin_exp hr.le u
        change ∫ y in Ioc 0 r, Real.sin y * Real.exp (-y * u) = _
        rw [show (fun y : ℝ => Real.sin y * Real.exp (-y * u)) = fun y => Real.sin y * Real.exp (-u * y) by
          ext y; ring_nf, this, show -r * u = -u * r by ring]
        field_simp
    _ = _ := by rw [integral_sub i1 i2, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

/-- Step 1: the last integral is at most `1/r`. -/
lemma s_near {r : ℝ} (hr : 0 < r) : |s r - π / 2| ≤ 1 / r := by
  rw [s_formula hr, sub_sub_cancel_left, abs_neg, ← Real.norm_eq_abs]
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
  refine (norm_integral_le_of_norm_le hi (.of_forall fun u => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    have p : 0 < 1 + u ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos p, div_le_one p]
    -- Cauchy's inequality gives the square of the numerator
    have c : (Real.cos r + u * Real.sin r) ^ 2 ≤ 1 + u ^ 2 := by
      nlinarith [sq_nonneg (Real.sin r - u * Real.cos r), Real.sin_sq_add_cos_sq r]
    rw [← abs_of_pos p, ← sq_le_sq]
    nlinarith [sq_nonneg u]
  · rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]; simp

lemma s_small (r : ℝ) : |s r| ≤ |r| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (f := Real.sinc) (C := 1)
    fun y _ => by simpa using Real.abs_sinc_le_one y
  simpa [s] using this

lemma s_neg (r : ℝ) : s (-r) = - s r := by
  have := intervalIntegral.integral_comp_neg (f := Real.sinc) (a := 0) (b := r)
  simp only [Real.sinc_neg, neg_zero] at this
  rw [s, s, this, intervalIntegral.integral_symm]

/-- Step 1: `s` is bounded. -/
lemma s_bounded (r : ℝ) : |s r| ≤ 3 := by
  wlog h : 0 ≤ r generalizing r
  · have := this (-r) (by linarith)
    rwa [s_neg, abs_neg] at this
  rcases le_or_gt r 1 with h1 | h1
  · exact (s_small r).trans (by rw [abs_of_nonneg h]; linarith)
  · have := abs_le.mp (s_near (by linarith : 0 < r))
    have k : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact h1.le
    rw [abs_le]
    constructor <;> linarith [this.1, this.2, Real.pi_gt_three, Real.pi_lt_four]

lemma s_top : Tendsto s atTop (𝓝 (π / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop 0] with r hr
  simpa using s_near hr

lemma s_zero : Tendsto s (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) s_small (by simpa using (continuous_abs.tendsto (0:ℝ)))

/-- An integral over the line as an integral over the positive half. -/
lemma fold {g : ℝ → ℂ} (ig : Integrable g) : ∫ y, g y = ∫ y in Ioi (0:ℝ), (g y + g (-y)) := by
  rw [integral_add ig.integrableOn (ig.comp_neg).integrableOn, integral_comp_neg_Ioi, neg_zero,
    add_comm, ← intervalIntegral.integral_Iic_add_Ioi ig.integrableOn ig.integrableOn]

/-! ### The truncated kernel -/

/-- `k(y) = 1/(π y)` for `ε < |y| < R`, and `0` elsewhere. -/
def k (ε R : ℝ) (y : ℝ) : ℂ := {y : ℝ | ε < |y| ∧ |y| < R}.indicator (fun y => ((1 / (π * y) : ℝ) : ℂ)) y

lemma measurable_ring (ε R : ℝ) : MeasurableSet {y : ℝ | ε < |y| ∧ |y| < R} :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

lemma k_measurable (ε R : ℝ) : Measurable (k ε R) :=
  Measurable.indicator (by fun_prop) (measurable_ring ε R)

lemma k_bound {ε : ℝ} (hε : 0 < ε) (R y : ℝ) : ‖k ε R y‖ ≤ 1 / (π * ε) := by
  unfold k
  by_cases h : y ∈ {y : ℝ | ε < |y| ∧ |y| < R}
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_mul,
      abs_of_pos Real.pi_pos]
    gcongr; exact h.1.le
  · rw [indicator_of_notMem h, norm_zero]; positivity

lemma k_support (ε R y : ℝ) (h : R ≤ |y|) : k ε R y = 0 :=
  indicator_of_notMem (fun h' : ε < |y| ∧ |y| < R => (not_lt.mpr h) h'.2) _

lemma k_compact (ε R : ℝ) : HasCompactSupport (k ε R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun y hy =>
    abs_le.mp (not_lt.mp fun h => hy (k_support ε R y h.le))

lemma k_integrable {ε : ℝ} (hε : 0 < ε) (R : ℝ) : Integrable (k ε R) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun y hy =>
    k_support ε R y (not_lt.mp fun h => hy (abs_le.mp h.le))
  exact Integrable.of_bound (k_measurable ε R).aestronglyMeasurable _ (.of_forall (k_bound hε R))

lemma k_odd (ε R y : ℝ) : k ε R (-y) = - k ε R y := by
  unfold k
  by_cases h : ε < |y| ∧ |y| < R
  · rw [indicator_of_mem (by simpa using h), indicator_of_mem (by simpa using h)]
    push_cast; rw [mul_neg, div_neg]
  · rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using h), neg_zero]

/-- Step 1: as the kernel is odd, its transform is an integral of a sine. -/
lemma k_transform {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (ξ : ℝ) :
    𝓕 (k ε R) ξ = -(2 * Complex.I / π) * ((s (2 * π * ξ * R) - s (2 * π * ξ * ε) : ℝ) : ℂ) := by
  set a := 2 * π * ξ
  let g : ℝ → ℂ := fun y => Complex.exp (-(a * y : ℝ) * Complex.I) * k ε R y
  have e : 𝓕 (k ε R) ξ = ∫ y, g y := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [g, smul_eq_mul]
    congr 2; simp only [a]; push_cast; ring
  have ig : Integrable g := by
    refine (k_integrable hε R).norm.mono' (Measurable.aestronglyMeasurable
      (Measurable.mul (by fun_prop) (k_measurable ε R))) (.of_forall fun y => ?_)
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have half := fold ig
  have pt (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : g y + g (-y) =
      (Ioo ε R).indicator (fun y => -(2 * Complex.I / π) * ((a * Real.sinc (a * y) : ℝ) : ℂ)) y := by
    have hy : 0 < y := hy
    by_cases h : y ∈ Ioo ε R
    · have hk : k ε R y = ((1 / (π * y) : ℝ) : ℂ) := by
        unfold k; rw [indicator_of_mem]; simpa [abs_of_pos hy] using h
      have sc : a * Real.sinc (a * y) = Real.sin (a * y) / y := by
        rcases eq_or_ne a 0 with h0 | h0
        · simp [h0]
        · rw [Real.sinc_of_ne_zero (by positivity)]; field_simp
      simp only [g]
      rw [indicator_of_mem h, k_odd, hk, sc, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      simp only [mul_neg, neg_neg, Complex.cos_neg, Complex.sin_neg]
      field_simp; ring
    · have hk : k ε R y = 0 := by
        unfold k; rw [indicator_of_notMem]; simpa [abs_of_pos hy] using h
      simp only [g]
      rw [indicator_of_notMem h, k_odd, hk]; simp
  rw [e, half, setIntegral_congr_fun measurableSet_Ioi pt, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (show Ioo ε R ⊆ Ioi 0 from fun y hy => hε.trans hy.1), integral_const_mul, integral_complex_ofReal,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
  congr 2
  have c (x y) : IntervalIntegrable Real.sinc volume x y := Real.continuous_sinc.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, s, s,
    intervalIntegral.integral_interval_sub_left (c _ _) (c _ _)]

/-- Step 1: the transforms have a common bound. -/
lemma k_transform_bound {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (ξ : ℝ) : ‖𝓕 (k ε R) ξ‖ ≤ 6 := by
  rw [k_transform hε hR, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h1 : |s (2 * π * ξ * R) - s (2 * π * ξ * ε)| ≤ 6 :=
    (abs_sub _ _).trans (by linarith [s_bounded (2 * π * ξ * R), s_bounded (2 * π * ξ * ε)])
  have h2 : ‖(2:ℂ)‖ * 1 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]; norm_num; linarith [Real.pi_gt_three]
  calc _ ≤ 1 * (6:ℝ) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
    _ = 6 := one_mul _

/-- The multiplier `-i sgn ξ`. -/
def m (ξ : ℝ) : ℂ := -Complex.I * (Real.sign ξ : ℂ)

/-- Step 1: the transforms tend to `-i sgn ξ`. -/
lemma k_transform_tendsto {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun z : ℝ × ℝ => 𝓕 (k z.1 z.2) ξ) (𝓝[>] 0 ×ˢ atTop) (𝓝 (m ξ)) := by
  have a0 : 2 * π * ξ ≠ 0 := by positivity
  have t1 : Tendsto (fun R => s (2 * π * ξ * R)) atTop (𝓝 (Real.sign ξ * (π / 2))) := by
    rcases lt_or_gt_of_ne hξ with h | h
    · rw [Real.sign_of_neg h, neg_one_mul]
      have : Tendsto (fun R => 2 * π * (-ξ) * R) atTop atTop :=
        tendsto_id.const_mul_atTop (by have := Real.pi_pos; have := neg_pos.mpr h; positivity)
      refine ((s_top.comp this).neg).congr fun R => ?_
      rw [Function.comp_apply, ← s_neg]; ring_nf
    · rw [Real.sign_of_pos h, one_mul]
      exact s_top.comp (tendsto_id.const_mul_atTop (by positivity))
  have t2 : Tendsto (fun ε => s (2 * π * ξ * ε)) (𝓝[>] 0) (𝓝 0) := by
    refine s_zero.comp ?_
    have : Tendsto (fun ε => 2 * π * ξ * ε) (𝓝 0) (𝓝 (2 * π * ξ * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t := (Complex.continuous_ofReal.tendsto _).comp
    ((t1.comp tendsto_snd).sub (t2.comp (tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := (atTop : Filter ℝ)))))
  have t := t.const_mul (-(2 * Complex.I / π))
  have v : -(2 * Complex.I / π) * ((Real.sign ξ * (π / 2) - 0 : ℝ) : ℂ) = m ξ := by
    have : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [m, sub_zero]; push_cast; field_simp
  rw [v] at t
  refine t.congr' ?_
  have ev : ∀ᶠ z : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, z.1 ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ z.2 :=
    Filter.Eventually.prod_mk (Ioo_mem_nhdsGT one_pos) (eventually_ge_atTop 1)
  filter_upwards [ev] with z hz
  exact (k_transform hz.1.1 (hz.1.2.le.trans hz.2) ξ).symm

end Arche.Lessons.SobolevSpaces.HilbertTransformKernel
