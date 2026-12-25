import Arche.Lessons.First.W5Exchange.TermwiseDerivative
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.StairsAndDiagonal.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.exchange.derivative.stairs-and-diagonal`: a power series
in a real `x` is differentiated term by term inside its border points, as often as one likes. The
coefficients are real or complex (`𝕜` is `ℝ` or `ℂ`). The convergence at `r` is that of the partial
sums and need not be absolute. Slopes come from the certified theorem on the slope of a series
(`ana.exchange.termwise-derivative`) on an interval `[-q, q]`; Mathlib's theorems on the derivative
of a power series are not used.
-/

open Arche.Lessons.First.W5Exchange Arche.Lessons.First.W5Near.Series

variable {𝕜 : Type*} [RCLike 𝕜] {c : ℕ → 𝕜} {r : ℝ}

/-- The `m`-th slope of the term `c_k x^k`, that is, `k(k-1)⋯(k-m+1) c_k x^(k-m)`. It is `0` for
`k < m`. -/
noncomputable def term (c : ℕ → 𝕜) (m k : ℕ) (x : ℝ) : 𝕜 :=
  (k.descFactorial m : 𝕜) * c k * (x : 𝕜) ^ (k - m)

theorem term_zero (k : ℕ) (x : ℝ) : term c 0 k x = c k * (x : 𝕜) ^ k := by simp [term]

theorem term_one (k : ℕ) (x : ℝ) : term c 1 k x = k * c k * (x : 𝕜) ^ (k - 1) := by simp [term]

/-- The slope of the `m`-th slope of a term is the `(m + 1)`-th. -/
theorem term_deriv (m k : ℕ) (x : ℝ) : HasDerivAt (term c m k) (term c (m + 1) k x) x := by
  have h := ((RCLike.ofRealCLM (K := 𝕜)).hasDerivAt (x := x)).fun_pow (k - m)
  refine (h.const_mul ((k.descFactorial m : 𝕜) * c k)).congr_deriv ?_
  rw [term, Nat.descFactorial_succ, Nat.sub_sub]
  simp only [RCLike.ofRealCLM_apply, RCLike.ofReal_one]
  push_cast
  ring

/-- If the series of `c_k r^k` converges, the numbers `|c_k| r^k` have a bound. -/
theorem exists_bound (hr : 0 < r) (h : ∃ v, ConvergesTo (fun k => c k * (r : 𝕜) ^ k) v) :
    ∃ M, ∀ k, ‖c k‖ * r ^ k ≤ M := by
  obtain ⟨v, hv⟩ := h
  have hv : Tendsto (fun n => ∑ k ∈ Finset.range n, c k * (r : 𝕜) ^ k) atTop (𝓝 v) := hv
  have t := ((hv.comp (tendsto_add_atTop_nat 1)).sub hv).norm
  obtain ⟨M, hM⟩ := t.bddAbove_range
  refine ⟨M, fun k => ?_⟩
  have := hM ⟨k, rfl⟩
  simpa [Finset.sum_range_succ, abs_of_pos hr] using this

/-- The bound for the `m`-th slopes on `|x| ≤ q`. -/
theorem term_le (hr : 0 < r) {M : ℝ} (hM : ∀ k, ‖c k‖ * r ^ k ≤ M) {q x : ℝ} (hx : |x| ≤ q)
    (m k : ℕ) :
    ‖term c m k x‖ ≤ M / r ^ m * (k.descFactorial m * (q / r) ^ (k - m)) := by
  have q0 : 0 ≤ q := (abs_nonneg x).trans hx
  rcases lt_or_ge k m with hk | hk
  · simp [term, Nat.descFactorial_eq_zero_iff_lt.2 hk]
  have e : ‖term c m k x‖ = k.descFactorial m * (‖c k‖ * |x| ^ (k - m)) := by
    simp [term, mul_assoc]
  have hc : ‖c k‖ ≤ M / r ^ k := (le_div_iff₀ (by positivity)).2 (hM k)
  have h0 : 0 ≤ M / r ^ k := (norm_nonneg _).trans hc
  have hrk : r ^ k = r ^ m * r ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  calc ‖term c m k x‖ = k.descFactorial m * (‖c k‖ * |x| ^ (k - m)) := e
    _ ≤ k.descFactorial m * (M / r ^ k * q ^ (k - m)) := by gcongr
    _ = _ := by rw [hrk, div_pow]; field_simp

/-- These bounds have a finite sum if `q < r`. -/
theorem bounds_summable (hr : 0 < r) (M : ℝ) {q : ℝ} (h0 : 0 ≤ q) (hq : q < r) (m : ℕ) :
    Summable fun k : ℕ => M / r ^ m * (k.descFactorial m * (q / r) ^ (k - m)) := by
  have h1 : ‖q / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_lt_one hr).2 hq
  refine Summable.mul_left _ ((summable_nat_add_iff m).1 ?_)
  refine ((summable_choose_mul_geometric_of_norm_lt_one m h1).mul_left (m.factorial : ℝ)).congr
    fun k => ?_
  rw [Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

/-- Inside `(-r, r)` the series of the `m`-th slopes converges absolutely. -/
theorem summable_term (hr : 0 < r) {M : ℝ} (hM : ∀ k, ‖c k‖ * r ^ k ≤ M) {x : ℝ} (hx : |x| < r)
    (m : ℕ) : Summable fun k => ‖term c m k x‖ :=
  .of_nonneg_of_le (fun _ => norm_nonneg _) (term_le hr hM le_rfl m)
    (bounds_summable hr M (abs_nonneg x) hx m)

/-- One step: the sum of the `m`-th slopes has the slope given by the sum of the `(m + 1)`-th. -/
theorem step (hr : 0 < r) {M : ℝ} (hM : ∀ k, ‖c k‖ * r ^ k ≤ M) {x : ℝ} (hx : |x| < r) (m : ℕ) :
    HasDerivAt (fun y => ∑' k, term c m k y) (∑' k, term c (m + 1) k x) x := by
  obtain ⟨q, hxq, hq⟩ := exists_between hx
  have q0 : 0 < q := (abs_nonneg x).trans_lt hxq
  have z : (0 : ℝ) ∈ Icc (-q) q := ⟨by linarith, q0.le⟩
  have sum {y : ℝ} (hy : |y| < r) (m : ℕ) :
      Tendsto (fun n => ∑ k ∈ Finset.range n, term c m k y) atTop (𝓝 (∑' k, term c m k y)) :=
    (summable_term hr hM hy m).of_norm.hasSum.tendsto_sum_nat
  obtain ⟨F, -, hF, hder⟩ := TermwiseDerivative.termwise_derivative (I := Icc (-q) q)
    (f := term c m) (f' := term c (m + 1)) ordConnected_Icc
    ⟨0, z, q, ⟨by linarith, le_rfl⟩, q0.ne⟩ (Metric.isBounded_Icc _ _)
    (fun k y _ => (term_deriv m k y).hasDerivWithinAt)
    ⟨_, (bounds_summable hr M q0.le hq (m + 1)).hasSum.tendsto_sum_nat⟩
    (fun k y hy => term_le hr hM (abs_le.2 hy) (m + 1) k)
    ⟨0, z, _, sum (by simpa using hr) m⟩
  obtain ⟨v, hv, hdv⟩ := hder x (abs_le.1 hxq.le)
  have near : Icc (-q) q ∈ 𝓝 x := Icc_mem_nhds (abs_lt.1 hxq).1 (abs_lt.1 hxq).2
  rw [← tendsto_nhds_unique hv (sum hx (m + 1))]
  refine (hdv.hasDerivAt near).congr_of_eventuallyEq ?_
  filter_upwards [near] with y hy
  exact tendsto_nhds_unique (sum ((abs_le.2 hy).trans_lt hq) m) (hF y hy)

/-- The `m`-th derivative of the sum is the sum of the `m`-th slopes. -/
theorem iterated (hr : 0 < r) {M : ℝ} (hM : ∀ k, ‖c k‖ * r ^ k ≤ M) (m : ℕ) :
    ∀ x : ℝ, |x| < r →
      iteratedDeriv m (fun y : ℝ => ∑' k, c k * (y : 𝕜) ^ k) x = ∑' k, term c m k x := by
  induction m with
  | zero => intro x _; simp only [iteratedDeriv_zero, term_zero]
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ, ← (step hr hM hx m).deriv]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy using ih y hy

/-- The claim `m10`. -/
theorem certificate {𝕜 : Type*} [RCLike 𝕜] {c : ℕ → 𝕜} {r : ℝ} (hr : 0 < r)
    (h : ∃ v, ConvergesTo (fun k => c k * (r : 𝕜) ^ k) v) :
    -- the numbers `|c_k| r^k` have a bound
    (∃ M, ∀ k, ‖c k‖ * r ^ k ≤ M) ∧
    -- every such bound `M` bounds the slopes of the terms on `|x| ≤ q`
    (∀ M, (∀ k, ‖c k‖ * r ^ k ≤ M) → ∀ q x : ℝ, |x| ≤ q → q < r → ∀ k : ℕ,
      ‖(k : 𝕜) * c k * (x : 𝕜) ^ (k - 1)‖ ≤ M / r * k * (q / r) ^ (k - 1)) ∧
    -- and these numbers have a finite sum
    (∀ M q : ℝ, 0 ≤ q → q < r → Summable fun k : ℕ => M / r * k * (q / r) ^ (k - 1)) ∧
    -- for `-r < x < r` both series converge, and the second is the slope of the first
    (∀ x : ℝ, -r < x → x < r →
      Summable (fun k => c k * (x : 𝕜) ^ k) ∧
      Summable (fun k : ℕ => (k : 𝕜) * c k * (x : 𝕜) ^ (k - 1)) ∧
      HasDerivAt (fun y : ℝ => ∑' k, c k * (y : 𝕜) ^ k)
        (∑' k : ℕ, (k : 𝕜) * c k * (x : 𝕜) ^ (k - 1)) x) ∧
    -- `term c m k` is the `m`-th slope of `c_k x^k`
    (∀ (m k : ℕ) (x : ℝ), iteratedDeriv m (fun y : ℝ => c k * (y : 𝕜) ^ k) x = term c m k x) ∧
    -- for every `m` the sum has an `m`-th derivative, the sum of the `m`-th slopes of the terms,
    -- and this again has a slope
    (∀ (m : ℕ) (x : ℝ), -r < x → x < r →
      Summable (fun k => term c m k x) ∧
      iteratedDeriv m (fun y : ℝ => ∑' k, c k * (y : 𝕜) ^ k) x = ∑' k, term c m k x ∧
      HasDerivAt (iteratedDeriv m fun y : ℝ => ∑' k, c k * (y : 𝕜) ^ k)
        (∑' k, term c (m + 1) k x) x) := by
  obtain ⟨M, hM⟩ := exists_bound hr h
  refine ⟨⟨M, hM⟩, fun M hM q x hx _ k => ?_, fun M q h0 hq => ?_, fun x h1 h2 => ?_,
    fun m k => ?_, fun m x h1 h2 => ?_⟩
  · simpa [term_one, mul_assoc] using term_le hr hM hx 1 k
  · simpa [mul_assoc] using bounds_summable hr M h0 hq 1
  · have hx := abs_lt.2 ⟨h1, h2⟩
    have s0 := (summable_term hr hM hx 0).of_norm
    have s1 := (summable_term hr hM hx 1).of_norm
    have d := step hr hM hx 0
    simp only [term_zero, zero_add, term_one] at s0 s1 d
    exact ⟨s0, s1, d⟩
  · induction m with
    | zero => intro x; simp only [iteratedDeriv_zero, term_zero]
    | succ m ih => intro x; rw [iteratedDeriv_succ, funext ih, (term_deriv m k x).deriv]
  · have hx := abs_lt.2 ⟨h1, h2⟩
    refine ⟨(summable_term hr hM hx m).of_norm, iterated hr hM m x hx,
      (step hr hM hx m).congr_of_eventuallyEq ?_⟩
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact iterated hr hM m y hy

end Arche.Developments.StairsAndDiagonal.Claim10
