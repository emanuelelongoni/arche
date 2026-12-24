import Arche.Lessons.Statistics.Defs
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Nat NNReal ENNReal
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.FalseUnbiased

/-- The mean square error as a number in `[0,∞]`. -/
def error {X : Type*} [MeasurableSpace X] (P : Measure X) (c : ℝ) (S : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((S x - c) ^ 2) ∂P

/-- The claim `prob.statistics.false-unbiased`. -/
def Claim : Prop := ∀ (X Θ : Type) [MeasurableSpace X] [Nonempty Θ] (P : Θ → Measure X)
  [∀ θ, IsProbabilityMeasure (P θ)] (g : Θ → ℝ) (S S' : X → ℝ), IsUnbiased P g S →
  Measurable S' → ¬ IsUnbiased P g S' → ¬ ∀ θ, error (P θ) (g θ) S' < error (P θ) (g θ) S

abbrev Pos := {r : ℝ≥0 // 0 < r}

/-- The Poisson laws with a positive parameter. -/
abbrev P (l : Pos) : Measure ℕ := poissonMeasure l.1

/-- The number to be estimated. -/
def g (l : Pos) : ℝ := Real.exp (-2 * l.1)

def S (k : ℕ) : ℝ := (-1) ^ k
def S' (k : ℕ) : ℝ := if Even k then 1 else 0

lemma S'_eq (k : ℕ) : S' k = (1 + S k) / 2 := by
  unfold S' S
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num

/-- `g` is the chance that two further independent observations are both `0`. -/
lemma g_meaning (l : Pos) : ((P l).prod (P l)).real {((0 : ℕ), (0 : ℕ))} = g l := by
  rw [← singleton_prod_singleton, measureReal_prod_prod, poissonMeasure_real_singleton, g,
    ← sq]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, ← Real.exp_natCast_mul]
  push_cast; ring_nf

lemma bound (k : ℕ) : ‖S k‖ ≤ 1 := by simp [S]

lemma integrable (l : Pos) : Integrable S (P l) :=
  .of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall bound)

/-- The exponential series of `-r`. -/
lemma expNeg (r : ℝ) : HasSum (fun k : ℕ => (-r) ^ k / k !) (Real.exp (-r)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (-r)

lemma mean (l : Pos) : ∫ k, S k ∂P l = g l := by
  have h := hasSum_integral_poissonMeasure (integrable l)
  have e := (expNeg l.1).mul_left (Real.exp (-l.1))
  rw [← Real.exp_add] at e
  rw [g, show -2 * (l.1 : ℝ) = -l.1 + -l.1 by ring]
  refine h.unique (e.congr_fun fun k => ?_)
  rw [S, smul_eq_mul, neg_pow (l.1 : ℝ)]
  ring

lemma unbiased : IsUnbiased P g S := ⟨.of_discrete, integrable, mean⟩

lemma mean' (l : Pos) : ∫ k, S' k ∂P l = (1 + g l) / 2 := by
  simp_rw [S'_eq, add_div]
  rw [integral_add (by simp) ((integrable l).div_const 2), integral_div 2 S, mean]
  simp

lemma g_lt (l : Pos) : g l < 1 := by
  have : 0 < (l.1 : ℝ) := l.2
  exact Real.exp_lt_one_iff.2 (by linarith)

lemma biased (l : Pos) : ∫ k, S' k ∂P l ≠ g l := by
  rw [mean']; have := g_lt l; intro h; linarith

lemma sqIntegrable (c : ℝ) (l : Pos) {f : ℕ → ℝ} (hf : ∀ k, |f k| ≤ 1) :
    Integrable (fun k => (f k - c) ^ 2) (P l) := by
  refine .of_bound Measurable.of_discrete.aestronglyMeasurable ((1 + |c|) ^ 2) (.of_forall fun k => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  gcongr
  exact (abs_sub _ _).trans (by linarith [hf k])

lemma bound' (k : ℕ) : |S' k| ≤ 1 := by unfold S'; split_ifs <;> simp

/-- For even `k` the errors are equal, for odd `k` they are `e^{-2λ}` and `1 + e^{-2λ}`. -/
lemma errors (l : Pos) (k : ℕ) : (Even k → |S k - g l| = |S' k - g l|) ∧
    (¬ Even k → |S' k - g l| = g l ∧ |S k - g l| = 1 + g l) := by
  have p : 0 < g l := Real.exp_pos _
  refine ⟨fun h => by simp [S, S', h], fun h => ?_⟩
  rw [S, S', (Nat.not_even_iff_odd.1 h).neg_one_pow, ite_eq_right h]
  constructor
  · rw [zero_sub, abs_neg, abs_of_pos p]
  · rw [abs_of_neg (by linarith)]; ring

lemma better (l : Pos) : ∫ k, (S' k - g l) ^ 2 ∂P l < ∫ k, (S k - g l) ^ 2 ∂P l := by
  have p : 0 < g l := Real.exp_pos _
  have i := sqIntegrable (g l) l bound
  have i' := sqIntegrable (g l) l bound'
  rw [← sub_pos, ← integral_sub i i', integral_pos_iff_support_of_nonneg (f := fun k => (S k - g l) ^ 2 - (S' k - g l) ^ 2) _
    (i.sub i')]
  · -- `X = 1` has a positive probability
    refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.2 (?_ : (1 : ℕ) ∈ _)))
    · have := poissonMeasure_real_singleton_pos 1 l.2
      exact (ENNReal.toReal_pos_iff.1 this).1
    · obtain ⟨a, b⟩ := (errors l 1).2 (by decide)
      rw [Function.mem_support, ← sq_abs, ← sq_abs (S' 1 - g l), a, b]
      nlinarith
  · intro k
    change 0 ≤ (S k - g l) ^ 2 - (S' k - g l) ^ 2
    rw [← sq_abs, ← sq_abs (S' k - g l)]
    by_cases h : Even k
    · rw [(errors l k).1 h, sub_self]
    · rw [((errors l k).2 h).1, ((errors l k).2 h).2]; nlinarith

/-- The coefficients of a power series that vanishes for all `r > 0` are zero. -/
lemma coefficients {c : ℕ → ℝ} (h : ∀ r : ℝ, 0 < r → HasSum (fun k => c k * r ^ k) 0) : c = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have rad : 1 ≤ p.radius := by
    refine p.le_radius_of_summable (r := 1) ?_
    have := (h 1 one_pos).summable.abs
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using this
  have fp : HasFPowerSeriesAt p.sum p 0 := (p.hasFPowerSeriesOnBall (one_pos.trans_le rad)).hasFPowerSeriesAt
  have val (r : ℝ) (hr : 0 < r) : p.sum r = 0 := by
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) c r
    rw [FormalMultilinearSeries.ofScalarsSum] at this
    change p.sum r = _ at this
    rw [this]
    simpa using (h r hr).tsum_eq
  have fr : ∃ᶠ r in 𝓝[≠] (0 : ℝ), p.sum r = 0 := by
    have : ∃ᶠ r in 𝓝[>] (0 : ℝ), p.sum r = 0 :=
      (eventually_mem_nhdsWithin.mono fun r hr => val r hr).frequently
    exact this.filter_mono (nhdsWithin_mono _ fun r hr => ne_of_gt hr)
  have z := fp.analyticAt.frequently_zero_iff_eventually_zero.1 fr
  have := fp.eq_zero_of_eventually z
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero (𝕜 := ℝ) ℝ).1 this

/-- There is no other unbiased estimator. -/
lemma unique {a : ℕ → ℝ} (ha : IsUnbiased P g a) : a = S := by
  have c : (fun k => (a k - S k) / k !) = 0 := by
    refine coefficients fun r hr => ?_
    let l : Pos := ⟨⟨r, hr.le⟩, hr⟩
    have h := (hasSum_integral_poissonMeasure (ha.integrable l)).sub
      (hasSum_integral_poissonMeasure (integrable l))
    rw [ha.mean, mean, sub_self] at h
    have := h.mul_left (Real.exp r)
    rw [mul_zero] at this
    refine this.congr_fun fun k => ?_
    change _ = Real.exp r * ((Real.exp (-r) * r ^ k / k !) * a k - (Real.exp (-r) * r ^ k / k !) * S k)
    rw [Real.exp_neg]
    have := Real.exp_pos r
    field_simp
  funext k
  have := congrFun c k
  simp only [Pi.zero_apply, div_eq_zero_iff] at this
  rcases this with h | h
  · linarith
  · exact absurd h (by positivity)

/-- The mean square error is the variance plus the square of the bias. -/
lemma decomposition {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
    {f : X → ℝ} (hf : MemLp f 2 Q) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂Q = Var[f; Q] + (∫ x, f x ∂Q - c) ^ 2 := by
  have i := hf.integrable (by norm_num)
  have i2 := (hf.sub (memLp_const (∫ x, f x ∂Q))).integrable_sq
  rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable]
  have e : ∀ x, (f x - c) ^ 2 = (f x - ∫ x, f x ∂Q) ^ 2 +
      (2 * (∫ x, f x ∂Q - c) * (f x - ∫ x, f x ∂Q) + (∫ x, f x ∂Q - c) ^ 2) := fun x => by ring
  simp_rw [e]
  have j := (i.sub (integrable_const (∫ x, f x ∂Q))).const_mul (2 * (∫ x, f x ∂Q - c))
  simp only [Pi.sub_apply] at i2 j
  rw [integral_add i2 (show Integrable (fun x => 2 * (∫ x, f x ∂Q - c) * (f x - ∫ x, f x ∂Q) +
    (∫ x, f x ∂Q - c) ^ 2) Q from j.add (integrable_const _)), integral_add j (integrable_const _),
    integral_const_mul, integral_sub i (integrable_const _)]
  simp

/-- prob.statistics.false-unbiased.witness. The claim is false. The number `e^{-2λ}` is the chance
that two further observations are `0`; `S = (-1)^X` is unbiased for it and is the only unbiased
estimator; `S'` is biased with the stated expectation and has a smaller mean square error for every
`λ > 0`; the mean square error is the variance plus the square of the bias. -/
theorem falseUnbiased : ¬ Claim ∧
    (∀ l : Pos, ((P l).prod (P l)).real {((0 : ℕ), (0 : ℕ))} = Real.exp (-2 * l.1)) ∧
    IsUnbiased P (fun l => Real.exp (-2 * l.1)) (fun k => (-1) ^ k) ∧
    (∀ a, IsUnbiased P (fun l => Real.exp (-2 * l.1)) a → a = fun k => (-1) ^ k) ∧
    (∀ l : Pos, ∫ k, (if Even k then (1 : ℝ) else 0) ∂P l = (1 + Real.exp (-2 * l.1)) / 2 ∧
      (1 + Real.exp (-2 * l.1)) / 2 ≠ Real.exp (-2 * l.1) ∧
      ∫ k, ((if Even k then (1 : ℝ) else 0) - Real.exp (-2 * l.1)) ^ 2 ∂P l <
        ∫ k, ((-1 : ℝ) ^ k - Real.exp (-2 * l.1)) ^ 2 ∂P l) ∧
    (∀ (X : Type) [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q] (f : X → ℝ),
      MemLp f 2 Q → ∀ c, ∫ x, (f x - c) ^ 2 ∂Q = Var[f; Q] + (∫ x, f x ∂Q - c) ^ 2) := by
  refine ⟨fun hc => ?_, g_meaning, unbiased, fun a => unique,
    fun l => ⟨mean' l, fun h => biased l ((mean' l).trans h), better l⟩,
    fun X _ Q _ f hf => decomposition Q hf⟩
  have : Nonempty Pos := ⟨⟨1, one_pos⟩⟩
  refine hc ℕ Pos P g S S' unbiased .of_discrete
    (fun h => biased this.some (h.mean _)) fun l => ?_
  unfold error
  rw [← ofReal_integral_eq_lintegral_ofReal (sqIntegrable _ l bound') (.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (sqIntegrable _ l bound) (.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun _ => sq_nonneg _) |>.2 (better l)

end Arche.Lessons.Statistics.FalseUnbiased
