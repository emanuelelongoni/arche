import Arche.Lessons.First.W5Exchange.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.exchange.limits.syrup-and-water`, stated in the problem
"Without the last point".

For `0 ≤ x < 1` the series converges, and `sum x` is the sum of the series `1 + x + x² + ⋯`, and `part n x = 1 + x + ⋯ + xⁿ`.
-/

open Filter Topology Set Finset
open Arche.Lessons.First.W5Exchange.Continuous (continuousAt_limit)

/-- The finite sum `1 + x + ⋯ + xⁿ`. -/
noncomputable def part (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (n + 1), x ^ i

/-- The sum of the series `1 + x + x² + ⋯`, for `0 ≤ x < 1`. (Where the series diverges, Lean has the value `0`.) -/
noncomputable def sum (x : ℝ) : ℝ := ∑' i : ℕ, x ^ i

/-- For `0 ≤ x < 1` the finite sums converge to `sum x`. -/
theorem part_tendsto {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun n => part n x) atTop (𝓝 (sum x)) :=
  (tendsto_add_atTop_iff_nat 1).2 (summable_geometric_of_lt_one h0 h1).hasSum.tendsto_sum_nat

/-- What is missing after the term `xⁿ` is `x^(n+1) + x^(n+2) + ⋯`. For `0 ≤ x ≤ q < 1` this is not negative, and term
by term at most `q^(n+1) + q^(n+2) + ⋯ = q^(n+1) / (1 - q)`. -/
theorem missing {q x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ q) (h1 : q < 1) (n : ℕ) :
    0 ≤ sum x - part n x ∧ sum x - part n x ≤ q ^ (n + 1) / (1 - q) := by
  have sx := summable_geometric_of_lt_one h0 (hx.trans_lt h1)
  have sq := summable_geometric_of_lt_one (h0.trans hx) h1
  have e : sum x - part n x = ∑' i : ℕ, x ^ (i + (n + 1)) := by
    rw [sub_eq_iff_eq_add', part, sum]
    exact (sx.sum_add_tsum_nat_add (n + 1)).symm
  have eq : ∑' i : ℕ, q ^ (i + (n + 1)) = q ^ (n + 1) / (1 - q) := by
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (h0.trans hx) h1, inv_mul_eq_div]
  rw [e]
  refine ⟨tsum_nonneg fun i => by positivity, ?_⟩
  rw [← eq]
  exact ((summable_nat_add_iff (n + 1)).2 sx).tsum_le_tsum
    (fun i => pow_le_pow_left₀ h0 hx _) ((summable_nat_add_iff (n + 1)).2 sq)

/-- A bound that does not depend on the point and goes to `0` gives uniform convergence. -/
theorem uniform_of_bound {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (h : ∀ n, ∀ x ∈ S, |f n x - g x| ≤ u n) :
    TendstoUniformlyOn f g atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hu.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_comm, Real.dist_eq]
  exact (h n x hx).trans_lt hn

/-- Continuity on `[0,q]` for every `q < 1` gives continuity on `[0,1)`, for it is decided close to
the point. -/
theorem glue {f : ℝ → ℝ} (h : ∀ q, 0 < q → q < 1 → ContinuousOn f (Icc 0 q)) :
    ContinuousOn f (Ico 0 1) := by
  rintro a ⟨h0, h1⟩
  obtain ⟨q, haq, hq⟩ := exists_between h1
  refine (h q (h0.trans_lt haq) hq a ⟨h0, haq.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds haq)] with x hx hxq
  exact ⟨hx.1, le_of_lt hxq⟩

/-- For every `n ≥ 1` there is a point `x` of `[0,1)` with `xⁿ = 1/2`: the `n`-th root of `1/2`. -/
theorem half {n : ℕ} (hn : 1 ≤ n) : ∃ x ∈ Ico (0 : ℝ) 1, x ^ n = 1 / 2 := by
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨(1 / 2 : ℝ) ^ (n : ℝ)⁻¹, ⟨by positivity,
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.2 p)⟩,
    Real.rpow_inv_natCast_pow (by norm_num) (by omega)⟩

/-- The claim `m9`. -/
theorem certificate :
    -- on [0,q] the powers converge uniformly to 0
    (∀ q : ℝ, 0 < q → q < 1 →
      TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) (fun _ => 0) atTop (Icc 0 q)) ∧
    -- on [0,1) they do not, since every power has the value 1/2 somewhere
    (∀ n : ℕ, 1 ≤ n → ∃ x ∈ Ico (0 : ℝ) 1, x ^ n = 1 / 2) ∧
    (¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) (fun _ => 0) atTop (Ico 0 1)) ∧
    -- the finite sums converge to the sum of the series, on [0,q] uniformly and with the error of
    -- the text
    (∀ x : ℝ, 0 ≤ x → x < 1 → Tendsto (fun n => part n x) atTop (𝓝 (sum x))) ∧
    (∀ q : ℝ, 0 < q → q < 1 →
      (∀ n, ∀ x ∈ Icc 0 q, |part n x - sum x| ≤ q ^ (n + 1) / (1 - q)) ∧
      TendstoUniformlyOn part sum atTop (Icc 0 q)) ∧
    -- continuity on every [0,q] gives continuity on [0,1)
    (∀ f : ℝ → ℝ, (∀ q, 0 < q → q < 1 → ContinuousOn f (Icc 0 q)) → ContinuousOn f (Ico 0 1)) ∧
    -- and so the sum of the series is continuous there
    ContinuousOn sum (Ico 0 1) ∧
    -- `1/(1-x)` is bounded and uniformly continuous on every [0,q]
    (∀ q : ℝ, 0 < q → q < 1 → (∃ C, ∀ x ∈ Icc 0 q, |1 / (1 - x)| ≤ C) ∧
      UniformContinuousOn (fun x : ℝ => 1 / (1 - x)) (Icc 0 q)) ∧
    -- and neither on [0,1)
    (¬ ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |1 / (1 - x)| ≤ C) ∧
    ¬ UniformContinuousOn (fun x : ℝ => 1 / (1 - x)) (Ico 0 1) := by
  have points (n : ℕ) (hn : 2 ≤ n) : 1 - 1 / (n : ℝ) ∈ Ico (0 : ℝ) 1 := by
    have p : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have a : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have b : 0 < 1 / (n : ℝ) := one_div_pos.2 (by linarith)
    constructor <;> linarith
  have error (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 q) :
      |part n x - sum x| ≤ q ^ (n + 1) / (1 - q) := by
    obtain ⟨a, b⟩ := missing hx.1 hx.2 h1 n
    rwa [abs_sub_comm, abs_of_nonneg a]
  have uniform (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : TendstoUniformlyOn part sum atTop (Icc 0 q) := by
    refine uniform_of_bound ?_ (error q h0 h1)
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - q)
    simpa using this
  refine ⟨fun q h0 h1 => ?_, fun n => half, fun h => ?_,
    fun x => part_tendsto, fun q h0 h1 => ⟨error q h0 h1, uniform q h0 h1⟩, fun f => glue,
    glue fun q h0 h1 => ?_, fun q h0 h1 => ⟨⟨1 / (1 - q), fun x hx => ?_⟩, ?_⟩, ?_, fun h => ?_⟩
  · refine uniform_of_bound (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1) fun n x hx => ?_
    rw [sub_zero, abs_of_nonneg (pow_nonneg hx.1 n)]
    exact pow_le_pow_left₀ hx.1 hx.2 n
  · obtain ⟨n, h, hn⟩ := ((Metric.tendstoUniformlyOn_iff.1 h (1 / 2) (by norm_num)).and
      (eventually_ge_atTop 1)).exists
    obtain ⟨x, hx, e⟩ := half hn
    have := h x hx
    rw [dist_comm, Real.dist_eq, sub_zero, e] at this
    exact (le_abs_self _).not_gt this
  · -- the uniform limit of the finite sums, by the theorem of the page
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun a => ?_)
    refine continuousAt_limit (f := fun n (x : Icc (0 : ℝ) q) => part n x)
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 (uniform q h0 h1)) fun n => ?_
    have : Continuous fun x : Icc (0 : ℝ) q => part n x := by unfold part; fun_prop
    exact this.continuousAt
  · have p : 0 < 1 - q := by linarith
    have := hx.2
    rw [abs_of_pos (one_div_pos.2 (by linarith))]
    exact one_div_le_one_div_of_le p (by linarith)
  · have bottom : ContinuousOn (fun x : ℝ => 1 - x) (Icc 0 q) := by fun_prop
    have pos (x : ℝ) (hx : x ∈ Icc 0 q) : 1 - x ≠ 0 := by linarith [hx.2]
    exact isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_const.div bottom pos)
  · rintro ⟨C, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 2)
    have h2 : (2 : ℝ) < n := (le_max_right _ _).trans_lt hn
    have := h _ (points n (by exact_mod_cast h2.le))
    rw [sub_sub_cancel, one_div_one_div] at this
    linarith [le_abs_self (n : ℝ), le_max_left C 2]
  · -- the points `1 - d` and `1 - d/2`
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 h 1 one_pos
    obtain ⟨d, hd0, hd⟩ := exists_between (lt_min hδ one_pos)
    have d1 : d < δ := hd.trans_le (min_le_left _ _)
    have d2 : d < 1 := hd.trans_le (min_le_right _ _)
    have := h (1 - d / 2) ⟨by linarith, by linarith⟩ (1 - d) ⟨by linarith, by linarith⟩ (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith)
    rw [Real.dist_eq, sub_sub_cancel, sub_sub_cancel,
      show 1 / (d / 2) - 1 / d = 1 / d by field_simp; norm_num, abs_of_pos (one_div_pos.2 hd0),
      div_lt_one hd0] at this
    linarith

end Arche.Developments.SyrupAndWater.Claim9
