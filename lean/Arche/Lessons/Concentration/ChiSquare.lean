import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace Arche.Lessons.Concentration.ChiSquare

/-- The mean of `F(Z)` for a variable `Z` with the density `e^{-x²/2}/√(2π)`. -/
lemma average (F : ℝ → ℝ) :
    ∫ x, F x ∂gaussianReal 0 1 = (√(2 * π))⁻¹ * ∫ x, exp (-(1 / 2) * x ^ 2) * F x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [mul_assoc]; congr 3; ring

/-- Step 1. The exponential mean of the square of one variable. -/
lemma exponential {s : ℝ} (hs : s < 1 / 2) :
    ∫ x, exp (s * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * s))⁻¹ := by
  have h : 0 < 1 - 2 * s := by linarith
  have e : ∀ x : ℝ, exp (-(1 / 2) * x ^ 2) * exp (s * x ^ 2) = exp (-((1 - 2 * s) / 2) * x ^ 2) :=
    fun x => by rw [← exp_add]; congr 1; ring
  rw [average, integral_congr_ae (Filter.Eventually.of_forall e), integral_gaussian,
    show π / ((1 - 2 * s) / 2) = 2 * π / (1 - 2 * s) by field_simp, sqrt_div (by positivity)]
  field_simp

lemma integrable_exponential {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x => exp (s * x ^ 2)) (gaussianReal 0 1) := by
  by_contra h
  have := exponential hs
  rw [integral_undef h] at this
  have h : 0 < 1 - 2 * s := by linarith
  have : 0 < (√(1 - 2 * s))⁻¹ := by positivity
  linarith

/-- Step 1. The mean of the square of one variable, by integration by parts. -/
lemma square : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have b : (0 : ℝ) < 1 / 2 := by norm_num
  have dv (x : ℝ) : HasDerivAt (fun x => -exp (-(1 / 2) * x ^ 2)) (x * exp (-(1 / 2) * x ^ 2)) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp).neg using 1
    simp; ring
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x)
    (v := fun x => -exp (-(1 / 2) * x ^ 2)) (u' := fun _ => 1)
    (v' := fun x => x * exp (-(1 / 2) * x ^ 2)) (fun x _ => hasDerivAt_id' x) (fun x _ => dv x)
    (by
      have := integrable_rpow_mul_exp_neg_mul_sq b (s := 2) (by norm_num)
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [rpow_two, Pi.mul_apply]; ring)
    (by
      refine (integrable_exp_neg_mul_sq b).neg.congr (Filter.Eventually.of_forall fun x => ?_)
      simp)
    (by
      refine (integrable_mul_exp_neg_mul_sq b).neg.congr (Filter.Eventually.of_forall fun x => ?_)
      simp)
  have e : ∀ x : ℝ, exp (-(1 / 2) * x ^ 2) * x ^ 2 = x * (x * exp (-(1 / 2) * x ^ 2)) :=
    fun x => by ring
  rw [average, integral_congr_ae (Filter.Eventually.of_forall e), parts]
  simp only [one_mul, integral_neg, neg_neg]
  rw [integral_gaussian, show π / (1 / 2) = 2 * π by ring]
  exact inv_mul_cancel₀ (by positivity)

lemma log_add {x : ℝ} (h : 0 ≤ x) : log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x => x - x ^ 2 / 2 + x ^ 3 / 3 - log (1 + x)
  have d (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (x ^ 3 / (1 + x)) x := by
    have h1 : 1 + x ≠ 0 := by positivity
    convert (((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub (((hasDerivAt_id' x).const_add 1).log h1) using 1
    field_simp; ring
  have mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      exact (d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have : 0 ≤ x := interior_subset hx
      rw [(d x this).deriv]; positivity
  have := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  simp only [g] at this
  norm_num at this
  linarith

lemma log_sub {x : ℝ} (h : 0 ≤ x) (h1 : x < 1) : log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity)
    (hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, h1⟩))
  norm_num [Finset.sum_range_succ] at this
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
  {Z : Fin k → Ω → ℝ}

/-- The mean of `e^{sQ}` is the `k`-th power of the one for a single variable. -/
lemma moment (hZ : ∀ i, Measurable (Z i)) (law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (ind : iIndepFun Z P) {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun ω => exp (s * ∑ i, Z i ω ^ 2)) P ∧
      mgf (fun ω => ∑ i, Z i ω ^ 2) P s = (√(1 - 2 * s))⁻¹ ^ k := by
  have sq : iIndepFun (fun i ω => Z i ω ^ 2) P := ind.comp (fun _ x => x ^ 2) fun _ => by fun_prop
  have meas (i) : Measurable fun ω => Z i ω ^ 2 := (hZ i).pow_const 2
  have int (i) : Integrable (fun ω => exp (s * Z i ω ^ 2)) P := by
    have := integrable_exponential hs
    rw [← law i] at this
    exact this.comp_measurable (hZ i)
  have one (i) : mgf (fun ω => Z i ω ^ 2) P s = (√(1 - 2 * s))⁻¹ := by
    rw [← exponential hs, ← law i, integral_map (hZ i).aemeasurable (by fun_prop)]; rfl
  have e : (∑ i, fun ω => Z i ω ^ 2) = fun ω => ∑ i, Z i ω ^ 2 := by
    funext ω; simp
  have a := sq.integrable_exp_mul_sum meas (s := Finset.univ) (t := s) fun i _ => int i
  have b := sq.mgf_sum meas Finset.univ (t := s)
  rw [e] at a b
  refine ⟨a, b.trans ?_⟩
  simp [one]

lemma root_power {x : ℝ} (hx : 0 < x) (k : ℕ) : √x ^ k = exp (k * (log x / 2)) := by
  rw [← log_sqrt hx.le, ← log_pow, exp_log (by positivity)]

/-- Step 2: large values. -/
theorem large (hZ : ∀ i, Measurable (Z i)) (law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (ind : iIndepFun Z P) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    P.real {ω | (1 + ε) * k ≤ ∑ i, Z i ω ^ 2} ≤ exp (-(k * ε ^ 2 / 12)) := by
  let s := ε / (1 + ε) / 2
  have e : 1 - 2 * s = (1 + ε)⁻¹ := by simp only [s]; field_simp; ring
  have hs : s < 1 / 2 := by
    have : 0 < (1 + ε)⁻¹ := by positivity
    linarith
  obtain ⟨int, m⟩ := moment hZ law ind hs
  refine (measure_ge_le_exp_mul_mgf _ (by positivity : 0 ≤ s) int).trans ?_
  rw [m, e, sqrt_inv, inv_inv, root_power (by positivity), ← exp_add]
  refine exp_le_exp.mpr ?_
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have : -s * ((1 + ε) * k) = -(k * (ε / 2)) := by simp only [s]; field_simp
  rw [this]
  have l := log_add h0.le
  have : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have : log (1 + ε) / 2 - ε / 2 ≤ -(ε ^ 2 / 12) := by linarith
  nlinarith

/-- Step 3: small values. -/
theorem small (hZ : ∀ i, Measurable (Z i)) (law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (ind : iIndepFun Z P) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    P.real {ω | ∑ i, Z i ω ^ 2 ≤ (1 - ε) * k} ≤ exp (-(k * ε ^ 2 / 4)) := by
  have h : 0 < 1 - ε := by linarith
  let s := ε / (1 - ε) / 2
  have s0 : 0 < s := by positivity
  have e : 1 - 2 * -s = (1 - ε)⁻¹ := by simp only [s]; field_simp; ring
  obtain ⟨int, m⟩ := moment hZ law ind (by linarith : -s < 1 / 2)
  refine (measure_le_le_exp_mul_mgf _ (by linarith : -s ≤ 0) int).trans ?_
  rw [m, e, sqrt_inv, inv_inv, root_power h, ← exp_add]
  refine exp_le_exp.mpr ?_
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have : - -s * ((1 - ε) * k) = k * (ε / 2) := by simp only [s]; field_simp
  rw [this]
  have : log (1 - ε) / 2 + ε / 2 ≤ -(ε ^ 2 / 4) := by linarith [log_sub h0.le h1]
  nlinarith

lemma integrable_square : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  by_contra h
  have := square
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- prob.concentration.chi-square.proof. -/
theorem length (hZ : ∀ i, Measurable (Z i)) (law : ∀ i, P.map (Z i) = gaussianReal 0 1)
    (ind : iIndepFun Z P) :
    ∫ ω, ∑ i, Z i ω ^ 2 ∂P = k ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      P.real {ω | (1 + ε) * k ≤ ∑ i, Z i ω ^ 2} ≤ exp (-(k * ε ^ 2 / 12)) ∧
      P.real {ω | ∑ i, Z i ω ^ 2 ≤ (1 - ε) * k} ≤ exp (-(k * ε ^ 2 / 4)) := by
  refine ⟨?_, fun ε h0 h1 => ⟨large hZ law ind h0 h1, small hZ law ind h0 h1⟩⟩
  have int (i) : Integrable (fun ω => Z i ω ^ 2) P := by
    have := integrable_square
    rw [← law i] at this
    exact this.comp_measurable (hZ i)
  have one (i) : ∫ ω, Z i ω ^ 2 ∂P = 1 := by
    rw [← square, ← law i, integral_map (hZ i).aemeasurable (by fun_prop)]
  rw [integral_finsetSum _ fun i _ => int i]
  simp [one]

/-- A linear combination of independent standard Gaussian variables is Gaussian, with the sum of the
squares of the coefficients as its variance. -/
lemma combination {d : ℕ} (v : Fin d → ℝ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun x => ∑ j, v j * x j) =
      gaussianReal 0 (Real.toNNReal (∑ j, v j ^ 2)) := by
  let μ := Measure.pi fun _ : Fin d => gaussianReal 0 1
  have ev (j : Fin d) : μ.map (fun x => x j) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).map_eq
  have law (j) : HasLaw (fun x : Fin d → ℝ => x j) (gaussianReal 0 1) μ :=
    ⟨(measurable_pi_apply j).aemeasurable, ev j⟩
  have ind : iIndepFun (fun j (x : Fin d → ℝ) => v j * x j) μ :=
    iIndepFun_pi (X := fun j x => v j * x) fun j => (measurable_const_mul (v j)).aemeasurable
  have g (j) := (law j).hasGaussianLaw.fun_smul (v j)
  have mem (j) : MemLp (fun x : Fin d → ℝ => v j * x j) 2 μ := (g j).memLp_two
  have sum : HasGaussianLaw (fun x : Fin d → ℝ => ∑ j, v j * x j) μ := by
    simpa [Finset.sum_fn] using ind.hasGaussianLaw_sum g
  rw [sum.map_eq_gaussianReal]
  have mean : ∫ x, ∑ j, v j * x j ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ => (mem j).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, (law j).integral_eq, integral_id_gaussianReal, mul_zero]
  have var : variance (fun x : Fin d → ℝ => ∑ j, v j * x j) μ = ∑ j, v j ^ 2 := by
    have := IndepFun.variance_sum (s := Finset.univ) (fun j _ => mem j)
      fun i _ j _ hij => ind.indepFun hij
    rw [show (∑ j, fun x : Fin d → ℝ => v j * x j) = fun x => ∑ j, v j * x j by
      funext x; simp] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [variance_const_mul, (law j).variance_eq, variance_id_gaussianReal]
    simp
  rw [mean, var]

end Arche.Lessons.Concentration.ChiSquare
