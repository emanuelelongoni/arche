import Arche.Lessons.First.W5Exchange.Derivative

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.StairsAndDiagonal.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.exchange.derivative.stairs-and-diagonal`, the exercise
"All steps at once". `I` is a bounded interval with more than one point, open or not, and slopes
are taken within `I`. The argument is that of the text: difference quotients, then the exchange of
two limits (`Arche.Lessons.First.W5Exchange.Limits.exchange_limits`). Mathlib's theorems on the
derivative of a limit are not used.
-/

open Arche.Lessons.First.W5Exchange

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The difference quotient of `f` for the step from `c` to `x`. -/
noncomputable def quotient (f : ℝ → V) (c x : ℝ) : V := (x - c)⁻¹ • (f x - f c)

/-- The number `r_{mn}` of the text: the least upper bound of all `‖fₘ'(x) - fₙ'(x)‖`, for pairs `m`, `n`
where these numbers have a bound. This is so for all large `m` and `n`. -/
noncomputable def r (I : Set ℝ) (f' : ℕ → ℝ → V) (m n : ℕ) : ℝ :=
  sSup ((fun x => ‖f' m x - f' n x‖) '' I)

/-- Part 1 for any bound of the slopes of `fₘ - fₙ`. -/
theorem quotients_close {I : Set ℝ} (hI : I.OrdConnected) {f f' : ℕ → ℝ → V}
    (hd : ∀ n, ∀ x ∈ I, HasDerivWithinAt (f n) (f' n x) I x) {m n : ℕ} {ε : ℝ}
    (h : ∀ x ∈ I, ‖f' m x - f' n x‖ ≤ ε) {x c : ℝ} (hx : x ∈ I) (hc : c ∈ I) (hxc : x ≠ c) :
    ‖quotient (f m) c x - quotient (f n) c x‖ ≤ ε := by
  have pos : 0 < |x - c| := abs_pos.2 (sub_ne_zero.2 hxc)
  have e : quotient (f m) c x - quotient (f n) c x
      = (x - c)⁻¹ • ((f m x - f n x) - (f m c - f n c)) := by
    rw [quotient, quotient, ← smul_sub]
    congr 1
    abel
  rw [e, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ pos, mul_comm]
  exact Derivative.differences hI hd h hx hc

/-- The claim `m4`. -/
theorem certificate [CompleteSpace V] {I : Set ℝ} (hI : I.OrdConnected) (hn : I.Nontrivial)
    (hb : Bornology.IsBounded I) {f f' : ℕ → ℝ → V} {g : ℝ → V}
    (hd : ∀ n, ∀ x ∈ I, HasDerivWithinAt (f n) (f' n x) I x)
    (hg : TendstoUniformlyOn f' g atTop I) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hv : ∃ v, Tendsto (fun n => f n x₀) atTop (𝓝 v)) :
    -- for large `m` and `n` the number `r_{mn}` is a bound, as small as we like
    (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      BddAbove ((fun x => ‖f' m x - f' n x‖) '' I) ∧ r I f' m n ≤ ε) ∧
    -- 1. `r_{mn}` (where there is a bound at all) bounds the difference of all quotients
    (∀ m n, BddAbove ((fun x => ‖f' m x - f' n x‖) '' I) → ∀ c ∈ I, ∀ x ∈ I, x ≠ c →
      ‖quotient (f m) c x - quotient (f n) c x‖ ≤ r I f' m n) ∧
    -- 2. the `fₙ` converge uniformly
    ∃ F : ℝ → V, TendstoUniformlyOn f F atTop I ∧
      ∀ c ∈ I,
        -- 3. the quotients converge uniformly in `x`, the limit of the `n`-th one at `c` is
        -- `fₙ'(c)`, these limits go to `g(c)`, and this is the limit of the quotient of `F`
        TendstoUniformlyOn (fun n => quotient (f n) c) (quotient F c) atTop (I \ {c}) ∧
        (∀ n, Tendsto (quotient (f n) c) (𝓝[I \ {c}] c) (𝓝 (f' n c))) ∧
        Tendsto (fun n => f' n c) atTop (𝓝 (g c)) ∧
        Tendsto (quotient F c) (𝓝[I \ {c}] c) (𝓝 (g c)) ∧
        -- so the limit has the slope `g(c)` at `c`
        HasDerivWithinAt F (g c) I c := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨F, hF⟩ := Derivative.converge_uniformly hI hb hd hg hx₀ hv
  refine ⟨fun ε hε => ?_, fun m n bdd c hc x hx hxc =>
    quotients_close hI hd (fun y hy => le_csSup bdd (mem_image_of_mem _ hy)) hx hc hxc,
    F, hF, fun c hc => ?_⟩
  · obtain ⟨N, hN⟩ := Derivative.derivatives_close hg hε
    refine ⟨N, fun m hm n hn' => ⟨⟨ε, ?_⟩, csSup_le (hn.nonempty.image _) ?_⟩⟩ <;>
    · rintro _ ⟨x, hx, rfl⟩
      exact hN m hm n hn' x hx
  have uniform : TendstoUniformlyOn (fun n => quotient (f n) c) (quotient F c) atTop (I \ {c}) :=
    Derivative.uniform_of_cauchy
      (fun ε hε => by
        obtain ⟨N, hN⟩ := Derivative.derivatives_close hg hε
        exact ⟨N, fun m hm n hn' x hx => quotients_close hI hd (hN m hm n hn') hx.1 hc hx.2⟩)
      fun x hx => ((hF.tendsto_at hx.1).sub (hF.tendsto_at hc)).const_smul _
  have limits (n : ℕ) : Tendsto (quotient (f n) c) (𝓝[I \ {c}] c) (𝓝 (f' n c)) :=
    hasDerivWithinAt_iff_tendsto_slope.1 (hd n c hc)
  have lim := hg.tendsto_at hc
  -- the theorem on two limits
  obtain ⟨l, h1, h2⟩ := Limits.exchange_limits (Derivative.mem_closure_diff hI hn hc)
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 uniform)
    fun n => Limits.limAt_restrict_iff.2 (limits n)
  have key : Tendsto (quotient F c) (𝓝[I \ {c}] c) (𝓝 (g c)) :=
    tendsto_nhds_unique h1 lim ▸ Limits.limAt_restrict_iff.1 h2
  exact ⟨uniform, limits, lim, key, hasDerivWithinAt_iff_tendsto_slope.2 key⟩

end Arche.Developments.StairsAndDiagonal.Claim4
