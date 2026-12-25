import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Smooth curves that approach a corner

The functions `f n x = √(x² + 1/n²)` for `n ≥ 1`. They converge uniformly to `|x|`, and their
derivatives converge at each point only.
-/

open Filter Topology
open scoped ContDiff

namespace Arche.Lessons.First.W5Exchange.Corner

/-- The hyperbola `y = √(x² + 1/n²)`. -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := √(x ^ 2 + 1 / (n : ℝ) ^ 2)

/-- The formula of the text for the slope. -/
noncomputable def slope (n : ℕ) (x : ℝ) : ℝ := x / √(x ^ 2 + 1 / (n : ℝ) ^ 2)

/-- The limit of the slopes: `1` on the right, `-1` on the left and `0` at `0`. -/
noncomputable def slopeLimit (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem inside_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 < x ^ 2 + 1 / (n : ℝ) ^ 2 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- `|x| ≤ f_n(x) ≤ |x| + 1/n`, since `(|x| + 1/n)² ≥ x² + 1/n²`. -/
theorem bounds (n : ℕ) (x : ℝ) : |x| ≤ f n x ∧ f n x ≤ |x| + 1 / n := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  · have square : x ^ 2 + 1 / (n : ℝ) ^ 2 ≤ (|x| + 1 / n) ^ 2 := by
      have h : 0 ≤ |x| * (1 / (n : ℝ)) := by positivity
      have e : (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 := by rw [div_pow, one_pow]
      rw [add_sq, sq_abs, e]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, square⟩

/-- The error is at most `1/n` at every point. -/
theorem error_le (n : ℕ) (x : ℝ) : |f n x - (|x|)| ≤ 1 / n := by
  obtain ⟨h, h'⟩ := bounds n x
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem uniform : TendstoUniformly f (fun x => |x|) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds he)]
    with n hn x
  rw [dist_comm, Real.dist_eq]
  exact (error_le n x).trans_lt hn

/-- Every `f_n` has derivatives of all orders. -/
theorem smooth {n : ℕ} (hn : 1 ≤ n) : ContDiff ℝ ∞ (f n) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (inside_pos hn x).ne'

/-- The formula for the slope. -/
theorem hasDerivAt {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : HasDerivAt (f n) (slope n x) x := by
  have h := (((hasDerivAt_id x).pow 2).add_const (1 / (n : ℝ) ^ 2)).sqrt (inside_pos hn x).ne'
  refine h.congr_deriv ?_
  change ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 / (2 * √(x ^ 2 + 1 / (n : ℝ) ^ 2)) = slope n x
  rw [show ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 1 = 2 * x by norm_num, mul_div_mul_left _ _ two_ne_zero]
  rfl

theorem slope_continuous {n : ℕ} (hn : 1 ≤ n) : Continuous (slope n) :=
  continuous_id.div (by fun_prop) fun x => (Real.sqrt_pos.mpr (inside_pos hn x)).ne'

/-- The slopes converge at each point. -/
theorem slope_tendsto (x : ℝ) : Tendsto (fun n => slope n x) atTop (𝓝 (slopeLimit x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [slope, slopeLimit]
  -- The denominator is `f_n(x)`, which tends to `|x|`.
  have h : Tendsto (fun n => x / f n x) atTop (𝓝 (x / |x|)) :=
    tendsto_const_nhds.div (uniform.tendsto_at x) (abs_ne_zero.mpr hx)
  have e : slopeLimit x = x / |x| := by
    rcases hx.lt_or_gt with h0 | h0
    · rw [slopeLimit, ite_eq_right h0.not_gt, ite_eq_left h0, abs_of_neg h0, div_neg, div_self hx]
    · rw [slopeLimit, ite_eq_left h0, abs_of_pos h0, div_self hx]
  rw [e]
  exact h

/-- The limit of the slopes jumps at `0`. -/
theorem slopeLimit_jumps : ¬ ContinuousAt slopeLimit 0 := by
  intro h
  have h0 : slopeLimit 0 = 0 := by simp [slopeLimit]
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (h.tendsto.comp h1)
  have e : slopeLimit ∘ (fun n : ℕ => 1 / ((n : ℝ) + 1)) = fun _ => 1 := by
    funext n
    exact ite_eq_left (by positivity)
  rw [e, h0] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- So the convergence of the slopes is not uniform: a uniform limit would be continuous. -/
theorem slope_not_uniform : ¬ TendstoUniformly slope slopeLimit atTop := fun h =>
  slopeLimit_jumps (h.continuous
    ((eventually_ge_atTop 1).mono fun _ hn => slope_continuous hn).frequently).continuousAt

/-- At the moving point `1/n` the slope is always `1/√2`, and the limit there is `1`. -/
theorem moving_point {n : ℕ} (hn : 1 ≤ n) :
    slope n (1 / n) = 1 / √2 ∧ slopeLimit (1 / n) = 1 := by
  have h : (0 : ℝ) < 1 / n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  refine ⟨?_, ite_eq_left h⟩
  have e : (1 / (n : ℝ)) ^ 2 + 1 / (n : ℝ) ^ 2 = 2 * (1 / (n : ℝ)) ^ 2 := by
    rw [div_pow, one_pow]; ring
  rw [slope, e, Real.sqrt_mul zero_le_two, Real.sqrt_sq h.le, mul_comm, ← div_div, div_self h.ne']

/-- ana.exchange.eg-corner. The bounds and the uniform convergence to `|x|`, a continuous function
without a derivative at `0`; the smoothness of each `f_n`; the slopes with their limit, which is
not continuous at `0`; the failure of uniform convergence, and the moving point `1/n`. -/
theorem corner :
    (∀ n : ℕ, 1 ≤ n → ∀ x, |x| ≤ f n x ∧ f n x ≤ |x| + 1 / n) ∧
    (∀ x : ℝ, ∀ n : ℕ, 1 ≤ n → (|x| + 1 / (n : ℝ)) ^ 2 ≥ x ^ 2 + 1 / (n : ℝ) ^ 2) ∧
    TendstoUniformly f (fun x => |x|) atTop ∧
    Continuous (fun x : ℝ => |x|) ∧ ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 ∧
    (∀ n : ℕ, 1 ≤ n → ContDiff ℝ ∞ (f n)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x, HasDerivAt (f n) (x / √(x ^ 2 + 1 / (n : ℝ) ^ 2)) x) ∧
    (∀ x > 0, Tendsto (fun n => deriv (f n) x) atTop (𝓝 1)) ∧
    (∀ x < 0, Tendsto (fun n => deriv (f n) x) atTop (𝓝 (-1))) ∧
    (∀ n : ℕ, 1 ≤ n → deriv (f n) 0 = 0) ∧
    (∀ n : ℕ, 1 ≤ n → Continuous (deriv (f n))) ∧
    ¬ ContinuousAt slopeLimit 0 ∧
    ¬ TendstoUniformly (fun n => deriv (f n)) slopeLimit atTop ∧
    (∀ n : ℕ, 1 ≤ n → deriv (f n) (1 / n) = 1 / √2 ∧ slopeLimit (1 / n) = 1) := by
  have d {n : ℕ} (hn : 1 ≤ n) : deriv (f n) = slope n := funext fun x => (hasDerivAt hn x).deriv
  have ev : ∀ᶠ n in atTop, deriv (f n) = slope n := (eventually_ge_atTop 1).mono fun _ hn => d hn
  have lim (x : ℝ) : Tendsto (fun n => deriv (f n) x) atTop (𝓝 (slopeLimit x)) :=
    (slope_tendsto x).congr' (ev.mono fun n hn => (congrFun hn x).symm)
  refine ⟨fun n _ => bounds n, fun x n hn => ?_, uniform, continuous_abs,
    not_differentiableAt_abs_zero, fun n => smooth, fun n => hasDerivAt, fun x hx => ?_,
    fun x hx => ?_, fun n hn => ?_, fun n hn => ?_, slopeLimit_jumps, fun h => ?_, fun n hn => ?_⟩
  · obtain ⟨_, h⟩ := bounds n x
    exact (Real.sqrt_le_iff.mp h).2
  · simpa only [slopeLimit, ite_eq_left hx] using lim x
  · simpa only [slopeLimit, ite_eq_right hx.not_gt, ite_eq_left hx] using lim x
  · rw [d hn, slope, zero_div]
  · rw [d hn]; exact slope_continuous hn
  · exact slope_not_uniform ((tendstoUniformly_congr ev).mp h)
  · rw [d hn]; exact moving_point hn

/-- The last paragraph: a curve that stays within `1/n` of another one may still turn quickly.
On `[-1/n, 1/n]` the slope of `f_n` rises from `-1/√2` to `1/√2`. -/
theorem turns_quickly {n : ℕ} (hn : 1 ≤ n) :
    (∀ x, |f n x - (|x|)| ≤ 1 / n) ∧
    deriv (f n) (-(1 / n)) = -(1 / √2) ∧ deriv (f n) (1 / n) = 1 / √2 := by
  refine ⟨error_le n, ?_, ?_⟩
  · rw [(hasDerivAt hn _).deriv, ← (moving_point hn).1, slope, slope, neg_sq, neg_div]
  · rw [(hasDerivAt hn _).deriv, (moving_point hn).1]

end Arche.Lessons.First.W5Exchange.Corner
