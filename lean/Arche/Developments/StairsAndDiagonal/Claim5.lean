import Arche.Lessons.First.W5Exchange.TermwiseDerivative
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.StairsAndDiagonal.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.exchange.derivative.stairs-and-diagonal`: the geometric
series is differentiated term by term. The term `k x^(k-1)` for `k ≥ 1` is written
`(k + 1) x ^ k` for `k ≥ 0`.
-/

open Arche.Lessons.First.W5Exchange Arche.Lessons.First.W5Near.Series

/-- For `0 ≤ q < 1` the series of the bounds `k q^(k-1)` has a value. -/
theorem bounds_summable {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun k : ℕ => ((k : ℝ) + 1) * q ^ k := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have := (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.add
    (summable_geometric_of_norm_lt_one hq)
  simpa only [add_mul, one_mul] using this

/-- The bound `|k x^(k-1)| ≤ k q^(k-1)` for `|x| ≤ q`. -/
theorem term_le {q x : ℝ} (hx : |x| ≤ q) (k : ℕ) :
    |((k : ℝ) + 1) * x ^ k| ≤ ((k : ℝ) + 1) * q ^ k := by
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  gcongr

/-- The sum of `k x^(k-1)` is `1/(1-x)²`, by the theorem on the slope of a series
(`ana.exchange.termwise-derivative`) on an interval `[-q, q]` that contains `x` inside. -/
theorem derivative_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * x ^ k) (1 / (1 - x) ^ 2) := by
  obtain ⟨q, hxq, hq⟩ := exists_between hx
  have q0 : 0 < q := (abs_nonneg x).trans_lt hxq
  have inside {y : ℝ} (hy : y ∈ Icc (-q) q) : |y| ≤ q := abs_le.2 hy
  -- the terms `x ^ (k + 1)`; the constant term `1` has the slope `0`
  obtain ⟨F, -, hF, hder⟩ := TermwiseDerivative.termwise_derivative (I := Icc (-q) q)
    (f := fun k y => y ^ (k + 1)) (f' := fun k y => ((k : ℝ) + 1) * y ^ k)
    ordConnected_Icc ⟨-q, by constructor <;> linarith, q, by constructor <;> linarith, by linarith⟩
    (Metric.isBounded_Icc _ _)
    (fun k y _ => by simpa using (hasDerivAt_pow (k + 1) y).hasDerivWithinAt)
    (M := fun k => ((k : ℝ) + 1) * q ^ k)
    ⟨_, (bounds_summable q0.le hq).hasSum.tendsto_sum_nat⟩
    (fun k y hy => term_le (inside hy) k)
    ⟨0, by constructor <;> linarith, 0, by simp [ConvergesTo]⟩
  have hxI : x ∈ Icc (-q) q := abs_le.1 hxq.le
  obtain ⟨v, hv, hdv⟩ := hder x hxI
  -- the sum of the series is `1/(1-y) - 1`
  have sum {y : ℝ} (hy : y ∈ Icc (-q) q) : F y = (1 - y)⁻¹ - 1 := by
    have g := (hasSum_geometric_of_abs_lt_one ((inside hy).trans_lt hq)).tendsto_sum_nat
    have g' := (g.comp (tendsto_add_atTop_nat 1)).sub_const 1
    refine tendsto_nhds_unique (hF y hy) (g'.congr fun n => ?_)
    simp [Finset.sum_range_succ']
  have ne : 1 - x ≠ 0 := by linarith [le_abs_self x]
  have d : HasDerivAt (fun y : ℝ => (1 - y)⁻¹ - 1) (1 / (1 - x) ^ 2) x := by
    have := (((hasDerivAt_id x).const_sub 1).inv ne).sub_const 1
    simpa using this
  have e : v = 1 / (1 - x) ^ 2 := by
    have near : Icc (-q) q ∈ 𝓝 x := Icc_mem_nhds (abs_lt.1 hxq).1 (abs_lt.1 hxq).2
    refine (hdv.hasDerivAt near).unique (d.congr_of_eventuallyEq ?_)
    filter_upwards [near] with y hy using sum hy
  have s : Summable fun k : ℕ => ((k : ℝ) + 1) * x ^ k :=
    .of_norm_bounded (bounds_summable q0.le hq) (term_le hxq.le)
  have := tendsto_nhds_unique hv s.hasSum.tendsto_sum_nat
  rw [← e, this]
  exact s.hasSum

/-- The claim `m5`. -/
theorem certificate :
    -- `1 + 2x + 3x² + ⋯ = 1/(1-x)²`, and this is the slope of the geometric series
    (∀ x : ℝ, |x| < 1 → HasSum (fun k : ℕ => ((k : ℝ) + 1) * x ^ k) (1 / (1 - x) ^ 2) ∧
      HasSum (fun k : ℕ => x ^ k) (1 / (1 - x)) ∧
      HasDerivAt (fun y : ℝ => ∑' k : ℕ, y ^ k) (∑' k : ℕ, ((k : ℝ) + 1) * x ^ k) x) ∧
    -- the bounds on `[-q, q]`, whose sum converges
    (∀ q : ℝ, 0 ≤ q → q < 1 →
      (∀ x : ℝ, |x| ≤ q → ∀ k : ℕ, |((k : ℝ) + 1) * x ^ k| ≤ ((k : ℝ) + 1) * q ^ k) ∧
      Summable fun k : ℕ => ((k : ℝ) + 1) * q ^ k) ∧
    -- on all of `-1 < x < 1` there are no such bounds with a convergent sum
    (¬ ∃ M : ℕ → ℝ, (∀ k : ℕ, ∀ x ∈ Ioo (-1 : ℝ) 1, |((k : ℝ) + 1) * x ^ k| ≤ M k) ∧ Summable M) ∧
    -- `1/3 + 2/9 + 3/27 + ⋯ = 3/4`
    HasSum (fun k : ℕ => ((k : ℝ) + 1) / 3 ^ (k + 1)) (3 / 4) := by
  refine ⟨fun x hx => ⟨derivative_series hx, ?_, ?_⟩,
    fun q h0 h1 => ⟨fun x hx k => term_le hx k, bounds_summable h0 h1⟩, ?_, ?_⟩
  · rw [one_div]; exact hasSum_geometric_of_abs_lt_one hx
  · rw [(derivative_series hx).tsum_eq]
    have ne : 1 - x ≠ 0 := by linarith [le_abs_self x]
    have d : HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (1 / (1 - x) ^ 2) x := by
      have := ((hasDerivAt_id' x).const_sub 1).fun_inv ne
      rwa [neg_neg] at this
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact tsum_geometric_of_abs_lt_one hy
  · rintro ⟨M, hM, hs⟩
    -- let `x → 1`: every bound `M k` is at least `k + 1`
    have ge (k : ℕ) : (1 : ℝ) ≤ M k := by
      have c : Tendsto (fun x : ℝ => |((k : ℝ) + 1) * x ^ k|) (𝓝[<] 1) (𝓝 (k + 1)) := by
        have : ContinuousAt (fun x : ℝ => |((k : ℝ) + 1) * x ^ k|) 1 := by fun_prop
        have t := this.tendsto
        rw [one_pow, mul_one, abs_of_nonneg (by positivity)] at t
        exact t.mono_left nhdsWithin_le_nhds
      have : (k : ℝ) + 1 ≤ M k := by
        refine le_of_tendsto c ?_
        filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx using hM k x hx
      linarith [k.cast_nonneg (α := ℝ)]
    have := ge_of_tendsto' hs.tendsto_atTop_zero ge
    norm_num at this
  · have h := (derivative_series (x := 1 / 3) (by rw [abs_of_pos] <;> norm_num)).mul_left (1 / 3)
    have e : (1 / 3 : ℝ) * (1 / (1 - 1 / 3) ^ 2) = 3 / 4 := by norm_num
    rw [e] at h
    refine h.congr_fun fun k => ?_
    rw [pow_succ, one_div_pow]
    field_simp

end Arche.Developments.StairsAndDiagonal.Claim5
