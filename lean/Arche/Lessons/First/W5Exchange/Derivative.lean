import Arche.Lessons.First.W5Exchange.Limits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiating a limit

`I` is a bounded interval with more than one point, open or not. The derivatives are taken within
`I`, so they are one-sided at the end points of `I`. The exchange of two limits
(`ana.exchange.limits`) is certified in `Limits.lean`. Mathlib's theorems on the derivative of a
limit are not used. Sequences are indexed from `0`.
-/

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Lessons.First.W5Exchange.Derivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- The beginning of the argument. For large `m` and `n` the number `ε` bounds `‖fₘ' - fₙ'‖` on
`I`, so it is at least the supremum `ε_{mn}` of the prose. -/
theorem derivatives_close {I : Set ℝ} {f' : ℕ → ℝ → V} {g : ℝ → V}
    (hg : TendstoUniformlyOn f' g atTop I) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ I, ‖f' m x - f' n x‖ ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hg (ε / 2) (half_pos hε))
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have h := dist_triangle_left (f' m x) (f' n x) (g x)
  rw [← dist_eq_norm]
  linarith [hN m hm x hx, hN n hn x hx]

/-- Step 1. The mean value inequality for `fₘ - fₙ`. -/
theorem differences {I : Set ℝ} (hI : I.OrdConnected) {f f' : ℕ → ℝ → V}
    (hd : ∀ n, ∀ x ∈ I, HasDerivWithinAt (f n) (f' n x) I x) {m n : ℕ} {ε : ℝ}
    (h : ∀ x ∈ I, ‖f' m x - f' n x‖ ≤ ε) {x c : ℝ} (hx : x ∈ I) (hc : c ∈ I) :
    ‖(f m x - f n x) - (f m c - f n c)‖ ≤ ε * |x - c| :=
  hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => f m x - f n x)
    (fun y hy => (hd m y hy).sub (hd n y hy)) h hc hx

omit [NormedSpace ℝ V] in
/-- If the maps are close to each other at one pace and converge at each point, then they converge
uniformly: let `m → ∞`. -/
theorem uniform_of_cauchy {S : Type*} {D : Set S} {q : ℕ → S → V} {r : S → V}
    (hq : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ D, ‖q m x - q n x‖ ≤ ε)
    (hr : ∀ x ∈ D, Tendsto (fun n => q n x) atTop (𝓝 (r x))) :
    TendstoUniformlyOn q r atTop D := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := hq (ε / 2) (half_pos hε)
  refine eventually_atTop.2 ⟨N, fun n hn x hx => ?_⟩
  have h : ‖r x - q n x‖ ≤ ε / 2 := le_of_tendsto ((hr x hx).sub_const (q n x)).norm
    (eventually_atTop.2 ⟨N, fun m hm => hN m hm n hn x hx⟩)
  rw [dist_eq_norm]
  linarith

/-- Step 2. The `fₙ` converge uniformly on `I`. -/
theorem converge_uniformly [CompleteSpace V] {I : Set ℝ} (hI : I.OrdConnected)
    (hb : Bornology.IsBounded I) {f f' : ℕ → ℝ → V} {g : ℝ → V}
    (hd : ∀ n, ∀ x ∈ I, HasDerivWithinAt (f n) (f' n x) I x)
    (hg : TendstoUniformlyOn f' g atTop I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) {v : V}
    (hv : Tendsto (fun n => f n x₀) atTop (𝓝 v)) :
    ∃ F : ℝ → V, TendstoUniformlyOn f F atTop I := by
  -- `l` bounds the distances in `I`.
  obtain ⟨l, hl⟩ := Metric.isBounded_iff.1 hb
  have hl0 : 0 ≤ l := dist_self x₀ ▸ hl hx₀ hx₀
  -- The estimate by a number that does not depend on `x`.
  have estimate {m n : ℕ} {ε : ℝ} (h : ∀ x ∈ I, ‖f' m x - f' n x‖ ≤ ε) (x : ℝ) (hx : x ∈ I) :
      ‖f m x - f n x‖ ≤ ‖f m x₀ - f n x₀‖ + ε * l := by
    have h1 := differences hI hd h hx hx₀
    have h2 : ε * |x - x₀| ≤ ε * l :=
      mul_le_mul_of_nonneg_left (hl hx hx₀) ((norm_nonneg _).trans (h x hx))
    have h3 := norm_add_le (f m x₀ - f n x₀) ((f m x - f n x) - (f m x₀ - f n x₀))
    rw [add_sub_cancel] at h3
    linarith
  have close : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ I, ‖f m x - f n x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hv.cauchySeq (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := derivatives_close hg (ε := ε / 2 / (l + 1)) (by positivity)
    refine ⟨max N M, fun m hm n hn x hx => ?_⟩
    have h1 := estimate (hM m (le_of_max_le_right hm) n (le_of_max_le_right hn)) x hx
    have h2 := hN m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    rw [dist_eq_norm] at h2
    have h3 : ε / 2 / (l + 1) * l ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  -- At each `x` the values form a Cauchy sequence.
  have lim (x : ℝ) : ∃ y, x ∈ I → Tendsto (fun n => f n x) atTop (𝓝 y) := by
    by_cases hx : x ∈ I
    · have : CauchySeq fun n => f n x := Metric.cauchySeq_iff.2 fun ε hε => by
        obtain ⟨N, hN⟩ := close (ε / 2) (half_pos hε)
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [dist_eq_norm]
        linarith [hN m hm n hn x hx]
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete this
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose F hF using lim
  exact ⟨F, uniform_of_cauchy close hF⟩

/-- Every point `c` of `I` is a limit of other points of `I`. -/
theorem mem_closure_diff {I : Set ℝ} (hI : I.OrdConnected) (hn : I.Nontrivial) {c : ℝ}
    (hc : c ∈ I) : c ∈ closure (I \ {c}) := by
  obtain ⟨p, hp, hpc⟩ := hn.exists_ne c
  -- The points `c + (p - c) / (n + 1)` lie in `I` and tend to `c`.
  have h : Tendsto (fun n : ℕ => c + (p - c) * (1 / ((n : ℝ) + 1))) atTop (𝓝 c) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (p - c) |>.const_add c
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨?_, ?_⟩)
  · have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have h2 := hI.convex.add_smul_sub_mem hc hp ⟨h0.le, h1⟩
    rwa [smul_eq_mul, mul_comm] at h2
  · have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact fun e => mul_ne_zero (sub_ne_zero.2 hpc) h0.ne' (add_eq_left.1 e)

/-- Step 3. The limit is differentiable at each `c` in `I` with the derivative `g(c)`. -/
theorem derivative_of_limit [CompleteSpace V] {I : Set ℝ} (hI : I.OrdConnected)
    (hn : I.Nontrivial) {f f' : ℕ → ℝ → V} {F g : ℝ → V}
    (hd : ∀ n, ∀ x ∈ I, HasDerivWithinAt (f n) (f' n x) I x)
    (hg : TendstoUniformlyOn f' g atTop I) (hF : TendstoUniformlyOn f F atTop I) {c : ℝ}
    (hc : c ∈ I) : HasDerivWithinAt F (g c) I c := by
  -- The difference quotients `qₙ` and `q` on `D = I \ {c}`.
  let q (n : ℕ) (x : ℝ) : V := (x - c)⁻¹ • (f n x - f n c)
  let r (x : ℝ) : V := (x - c)⁻¹ • (F x - F c)
  have pointwise : ∀ x ∈ I \ {c}, Tendsto (fun n => q n x) atTop (𝓝 (r x)) := fun x hx =>
    ((hF.tendsto_at hx.1).sub (hF.tendsto_at hc)).const_smul _
  -- By Step 1 the `qₙ` are close to each other at one pace.
  have close : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ I \ {c}, ‖q m x - q n x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := derivatives_close hg hε
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have pos : 0 < |x - c| := abs_pos.2 (sub_ne_zero.2 hx.2)
    have h := differences hI hd (hN m hm n hn) hx.1 hc
    have e : q m x - q n x = (x - c)⁻¹ • ((f m x - f n x) - (f m c - f n c)) := by
      simp only [q]
      rw [← smul_sub]
      congr 1
      abel
    rw [e, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ pos, mul_comm]
    exact h
  have uniform : TendstoUniformlyOn q r atTop (I \ {c}) := uniform_of_cauchy close pointwise
  -- For each `n` the limit of `qₙ` at `c` is `fₙ'(c)`.
  have limits (n : ℕ) : Limits.LimAt (fun x : ↥(I \ {c}) => q n x) c (f' n c) :=
    Limits.limAt_restrict_iff.2 (hasDerivWithinAt_iff_tendsto_slope.1 (hd n c hc))
  -- Exchange the two limits.
  obtain ⟨l, h1, h2⟩ := Limits.exchange_limits (mem_closure_diff hI hn hc)
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 uniform) limits
  have e : l = g c := tendsto_nhds_unique h1 (hg.tendsto_at hc)
  rw [← e]
  exact hasDerivWithinAt_iff_tendsto_slope.2 (Limits.limAt_restrict_iff.1 h2)

/-- **`ana.exchange.derivative.proof`.** Let `I` be a bounded interval with more than one point and
`V` a real Banach space. If the `fₙ : I → V` are differentiable, their derivatives converge
uniformly on `I` to `g`, and `fₙ(x₀)` converges for one point `x₀` of `I`, then the `fₙ` converge
uniformly on `I` to a function `F`, which is differentiable on `I` with the derivative `g`. -/
theorem exchange_derivative [CompleteSpace V] {I : Set ℝ} (hI : I.OrdConnected)
    (hn : I.Nontrivial) (hb : Bornology.IsBounded I) {f f' : ℕ → ℝ → V} {g : ℝ → V}
    (hd : ∀ n, ∀ x ∈ I, HasDerivWithinAt (f n) (f' n x) I x)
    (hg : TendstoUniformlyOn f' g atTop I)
    (hv : ∃ x₀ ∈ I, ∃ v, Tendsto (fun n => f n x₀) atTop (𝓝 v)) :
    ∃ F : ℝ → V, TendstoUniformlyOn f F atTop I ∧ ∀ c ∈ I, HasDerivWithinAt F (g c) I c := by
  obtain ⟨x₀, hx₀, v, hv⟩ := hv
  obtain ⟨F, hF⟩ := converge_uniformly hI hb hd hg hx₀ hv
  exact ⟨F, hF, fun c hc => derivative_of_limit hI hn hd hg hF hc⟩

end Arche.Lessons.First.W5Exchange.Derivative
