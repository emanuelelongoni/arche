import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `ana.waves.false-moments.witness`.

A function on `[0, ∞)` is a function on `ℝ` of which only the values in `[0, ∞)` matter. The
integrals are Lebesgue integrals over `(0, ∞)`; integrability is part of what is proved.
-/

namespace Arche.Lessons.Next.CxWaves.FalseMoments

open MeasureTheory Set Filter Topology Polynomial

/-- The function of the witness, `e^{-s} sin s` with `s = x^{1/4}`. -/
noncomputable def wit (x : ℝ) : ℝ := Real.exp (-x ^ (1 / 4 : ℝ)) * Real.sin (x ^ (1 / 4 : ℝ))

/-- The refuted claim. -/
def Claim : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Ici 0) →
    (∀ n : ℕ, IntegrableOn (fun x => x ^ n * |f x|) (Ioi 0)) →
    (∀ n : ℕ, ∫ x in Ioi (0 : ℝ), x ^ n * f x = 0) → ∀ x ∈ Ici (0 : ℝ), f x = 0

/-- `e^{-rs}` falls faster than every power of `s`. -/
theorem integrable_real (m : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s ^ m * Real.exp (-r * s)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m) (b := r)
    (by have : (0 : ℝ) ≤ m := m.cast_nonneg
        linarith) one_pos hr
  simpa only [Real.rpow_natCast, Real.rpow_one] using h

/-- The absolute value of `s^m e^{-ws}`. -/
theorem norm_term (m : ℕ) (w : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖(s : ℂ) ^ m * Complex.exp (-w * s)‖ = s ^ m * Real.exp (-w.re * s) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_exp]
  simp

/-- `s^m e^{-ws}` is integrable if `w` has positive real part. -/
theorem integrable_complex (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ m * Complex.exp (-w * s)) (Ioi 0) := by
  refine Integrable.mono' (integrable_real m hw)
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact (norm_term m w hs).le

/-- `s^m e^{-ws}` tends to `0`. -/
theorem tendsto_term (m : ℕ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun s : ℝ => (s : ℂ) ^ m * Complex.exp (-w * s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m w.re hw
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [norm_term m w hs, Real.rpow_natCast]

/-- The derivative of `e^{-ws}`. -/
theorem deriv_exp (w : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-w * s)) (Complex.exp (-w * s) * (-w)) s := by
  have h := ((hasDerivAt_id s).ofReal_comp.const_mul (-w)).cexp
  simpa using h

/-- Repeated integration by parts: `∫ s^m e^{-ws} ds = m! / w^{m+1}`. -/
theorem laplace {w : ℂ} (hw : 0 < w.re) (m : ℕ) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m * Complex.exp (-w * s) = (m.factorial : ℂ) / w ^ (m + 1) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  induction m with
  | zero =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (f := fun s : ℝ => -w⁻¹ * ((s : ℂ) ^ 0 * Complex.exp (-w * s)))
      (f' := fun s : ℝ => (s : ℂ) ^ 0 * Complex.exp (-w * s)) (m := 0)
      (fun s _ => by
        have := (deriv_exp w s).const_mul (-w⁻¹)
        simp only [pow_zero, one_mul]
        convert this using 1
        field_simp)
      (integrable_complex 0 hw) (by simpa using (tendsto_term 0 hw).const_mul (-w⁻¹))
    rw [h]
    simp
  | succ m ih =>
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ => (s : ℂ) ^ (m + 1) * Complex.exp (-w * s))
        (((m : ℂ) + 1) * ((s : ℂ) ^ m * Complex.exp (-w * s)) -
          w * ((s : ℂ) ^ (m + 1) * Complex.exp (-w * s))) s := fun s _ => by
      have h₁ : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (m + 1) * Complex.exp (-w * s))
          (((m + 1 : ℕ) : ℂ) * (s : ℂ) ^ m * ((1 : ℝ) : ℂ) * Complex.exp (-w * s) +
            (s : ℂ) ^ (m + 1) * (Complex.exp (-w * s) * (-w))) s :=
        ((hasDerivAt_id s).ofReal_comp.pow (m + 1)).mul (deriv_exp w s)
      convert h₁ using 1
      push_cast
      ring
    have i₁ := (integrable_complex m hw).const_mul ((m : ℂ) + 1)
    have i₂ := (integrable_complex (m + 1) hw).const_mul w
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i₁.sub i₂) (tendsto_term (m + 1) hw)
    rw [integral_sub i₁ i₂, integral_const_mul, integral_const_mul, ih] at h
    have h' : w * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (m + 1) * Complex.exp (-w * s) =
        ((m : ℂ) + 1) * ((m.factorial : ℂ) / w ^ (m + 1)) := by
      have h0 : (0 : ℂ) - ((0 : ℝ) : ℂ) ^ (m + 1) * Complex.exp (-w * ((0 : ℝ) : ℂ)) = 0 := by simp
      rw [h0] at h
      linear_combination -h
    rw [← mul_right_inj' hw0, h', Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `(1 - i)^{4n+4} = (-4)^{n+1}`. -/
theorem fourth_power (n : ℕ) : (1 - Complex.I) ^ (4 * n + 4) = (-4 : ℂ) ^ (n + 1) := by
  have h : (1 - Complex.I) ^ 4 = -4 := by
    linear_combination (Complex.I ^ 2 - 4 * Complex.I + 5) * Complex.I_sq
  rw [show 4 * n + 4 = 4 * (n + 1) by ring, pow_mul, h]

/-- `4s³ (s⁴)ⁿ f(s⁴)` is the imaginary part of `4 s^{4n+3} e^{-(1-i)s}`. -/
theorem substituted (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ((4 : ℝ) * s ^ ((4 : ℝ) - 1)) • ((s ^ (4 : ℝ)) ^ n * wit (s ^ (4 : ℝ))) =
      4 * ((s : ℂ) ^ (4 * n + 3) * Complex.exp (-(1 - Complex.I) * s)).im := by
  have h₁ : (s ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = s := by
    rw [← Real.rpow_mul hs.le]
    norm_num
  have h₂ : s ^ ((4 : ℝ) - 1) = s ^ 3 := by
    rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have h₃ : s ^ (4 : ℝ) = s ^ 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have h₄ : (Complex.exp (-(1 - Complex.I) * s)).im = Real.exp (-s) * Real.sin s := by
    rw [Complex.exp_im]
    simp
  rw [wit, h₁, h₂, h₃, ← Complex.ofReal_pow, Complex.im_ofReal_mul, h₄, smul_eq_mul]
  ring

/-- The real part of `1 - i` is positive. -/
theorem re_pos : 0 < (1 - Complex.I).re := by simp

/-- The integrals of `xⁿ f(x)`, before their value is known to be real. -/
theorem moment (n : ℕ) : ∫ x in Ioi (0 : ℝ), x ^ n * wit x =
    4 * (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (4 * n + 3) * Complex.exp (-(1 - Complex.I) * s)).im := by
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun x => x ^ n * wit x) (p := 4) (by norm_num),
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => substituted n hs), integral_const_mul]
  congr 1
  exact Complex.imCLM.integral_comp_comm (integrable_complex _ re_pos)

/-- `xⁿ f(x)` is integrable. -/
theorem integrable_moment (n : ℕ) : IntegrableOn (fun x => x ^ n * wit x) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (p := 4) (by norm_num), abs_of_pos (by norm_num)]
  refine IntegrableOn.congr_fun ?_ (fun s hs => (substituted n hs).symm) measurableSet_Ioi
  exact (Complex.imCLM.integrable_comp (integrable_complex (4 * n + 3) re_pos)).const_mul 4

/-- `xⁿ |f(x)|` is integrable. -/
theorem integrable_abs (n : ℕ) : IntegrableOn (fun x => x ^ n * |wit x|) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrable_moment n).norm (fun x hx => ?_) measurableSet_Ioi
  have hx' : 0 < x := hx
  simp [abs_of_pos hx']

/-- All integrals vanish. -/
theorem moment_zero (n : ℕ) : ∫ x in Ioi (0 : ℝ), x ^ n * wit x = 0 := by
  rw [moment, laplace re_pos, show 4 * n + 3 + 1 = 4 * n + 4 by ring, fourth_power]
  have h : (((4 * n + 3).factorial : ℂ) / (-4 : ℂ) ^ (n + 1)) =
      ((((4 * n + 3).factorial : ℝ) / (-4 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.ofReal_im, mul_zero]

/-- On a bounded interval `∫ f p = 0` for all polynomials `p`. -/
theorem poly_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ n : ℕ, ∫ x in a..b, x ^ n * f x = 0) (p : ℝ[X]) : ∫ x in a..b, f x * p.eval x = 0 := by
  have hi (q : ℝ[X]) : IntervalIntegrable (fun x => f x * q.eval x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact hf.mul q.continuous.continuousOn
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, mul_add]
    rw [intervalIntegral.integral_add (hi p) (hi q), hp, hq, add_zero]
  | monomial n c =>
    have e : (fun x => f x * (monomial n c).eval x) = fun x => c * (x ^ n * f x) := by
      funext x
      rw [eval_monomial]
      ring
    rw [e, intervalIntegral.integral_const_mul, h, mul_zero]

/-- The estimate of the last paragraph: `∫ f²` is at most `ε ∫ |f|`. -/
theorem square_small {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ n : ℕ, ∫ x in a..b, x ^ n * f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in a..b, f x ^ 2 ≤ ε * ∫ x in a..b, |f x| := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f hf ε hε
  have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have i₁ : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hf.pow 2)
  have i₂ : IntervalIntegrable (fun x => f x * p.eval x) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hf.mul p.continuous.continuousOn)
  have i₃ : IntervalIntegrable (fun x => ε * |f x|) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact continuousOn_const.mul hf.abs)
  rw [← intervalIntegral.integral_const_mul, ← sub_zero (∫ x in a..b, f x ^ 2),
    ← poly_zero hab hf h p, ← intervalIntegral.integral_sub i₁ i₂]
  refine intervalIntegral.integral_mono_on hab.le (i₁.sub i₂) i₃ fun x hx => ?_
  calc f x ^ 2 - f x * p.eval x = f x * (f x - p.eval x) := by ring
    _ ≤ |f x * (f x - p.eval x)| := le_abs_self _
    _ = |p.eval x - f x| * |f x| := by rw [abs_mul, abs_sub_comm, mul_comm]
    _ ≤ ε * |f x| := mul_le_mul_of_nonneg_right (hp x hx).le (abs_nonneg _)

/-- What is true: on a closed bounded interval the claim holds. -/
theorem bounded_interval {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ n : ℕ, ∫ x in a..b, x ^ n * f x = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  by_contra! hne
  obtain ⟨c, hc, hfc⟩ := hne
  have hpos : 0 < ∫ x in a..b, f x ^ 2 :=
    intervalIntegral.integral_pos hab (hf.pow 2) (fun x _ => sq_nonneg _) ⟨c, hc, by positivity⟩
  have hI : 0 ≤ ∫ x in a..b, |f x| :=
    intervalIntegral.integral_nonneg hab.le fun x _ => abs_nonneg _
  set I := ∫ x in a..b, |f x|
  set S := ∫ x in a..b, f x ^ 2
  have hs := square_small hab hf h (ε := S / (2 * (I + 1))) (by positivity)
  have : S / (2 * (I + 1)) * I < S := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact absurd hs (not_le.2 this)

/-- `ana.waves.false-moments.witness`: the claim is false. The function `e^{-s} sin s` with
`s = x^{1/4}` is continuous, not `0`, and has finite integrals of `xⁿ|f|`; the integrals of `xⁿ f`
have the stated values, all `0`. On a closed bounded interval the claim holds. -/
theorem witness :
    ¬ Claim ∧
    (ContinuousOn wit (Ici 0) ∧ (∃ x ∈ Ici (0 : ℝ), wit x ≠ 0) ∧
      (∀ n : ℕ, IntegrableOn (fun x => x ^ n * |wit x|) (Ioi 0)) ∧
      ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), x ^ n * wit x = 0) ∧
    (∀ w : ℂ, 0 < w.re → ∀ m : ℕ,
      IntegrableOn (fun s : ℝ => (s : ℂ) ^ m * Complex.exp (-w * s)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ m * Complex.exp (-w * s) = (m.factorial : ℂ) / w ^ (m + 1)) ∧
    (∀ n : ℕ,
      ∫ x in Ioi (0 : ℝ), x ^ n * wit x =
        4 * (∫ s in Ioi (0 : ℝ),
          (s : ℂ) ^ (4 * n + 3) * Complex.exp (-(1 - Complex.I) * s)).im ∧
      ∫ x in Ioi (0 : ℝ), x ^ n * wit x =
        4 * (((4 * n + 3).factorial : ℂ) / (1 - Complex.I) ^ (4 * n + 4)).im ∧
      (1 - Complex.I) ^ (4 * n + 4) = (-4 : ℂ) ^ (n + 1)) ∧
    (∀ (a b : ℝ) (f : ℝ → ℝ), a < b → ContinuousOn f (Icc a b) →
      (∀ n : ℕ, ∫ x in a..b, x ^ n * f x = 0) → ∀ x ∈ Icc a b, f x = 0) := by
  have hc : ContinuousOn wit (Ici 0) := by
    have h : Continuous fun x : ℝ => x ^ (1 / 4 : ℝ) := Real.continuous_rpow_const (by norm_num)
    exact ((Real.continuous_exp.comp h.neg).mul (Real.continuous_sin.comp h)).continuousOn
  have h1 : wit 1 ≠ 0 := by
    have : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
    rw [wit, Real.one_rpow]
    positivity
  refine ⟨fun h => h1 (h wit hc integrable_abs moment_zero 1 (by simp)),
    ⟨hc, ⟨1, by simp, h1⟩, integrable_abs, moment_zero⟩,
    fun w hw m => ⟨integrable_complex m hw, laplace hw m⟩,
    fun n => ⟨moment n, ?_, fourth_power n⟩, fun a b f hab hf h => bounded_interval hab hf h⟩
  rw [moment, laplace re_pos]

end Arche.Lessons.Next.CxWaves.FalseMoments
