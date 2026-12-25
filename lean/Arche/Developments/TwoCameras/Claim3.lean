import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the section "Calculating with errors" (the product, the chain, and the simple rules).
-/

/-- The error `r` is small compared with the step: `r(h)/h` goes to 0 if `h` does. `S` is the set
of the steps that are allowed; `h = 0` is left out. -/
def Small (S : Set ℝ) (r : ℝ → ℝ) : Prop :=
  Tendsto (fun h => r h / h) (𝓝[S \ {0}] 0) (𝓝 0)

/-- The same without a division. -/
theorem small_iff (S : Set ℝ) (r : ℝ → ℝ) :
    Small S r ↔ ∀ ε > 0, ∃ δ > 0, ∀ h ∈ S, h ≠ 0 → |h| < δ → |r h| ≤ ε * |h| := by
  unfold Small
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq, sub_zero, abs_div]
  constructor
  · intro H ε hε
    obtain ⟨δ, hδ, K⟩ := H ε hε
    refine ⟨δ, hδ, fun h hS h0 hh => ?_⟩
    exact ((div_lt_iff₀ (abs_pos.2 h0)).1 (K ⟨hS, h0⟩ hh)).le
  · intro H ε hε
    obtain ⟨δ, hδ, K⟩ := H (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun {h} hS hh => ?_⟩
    have p : 0 < |h| := abs_pos.2 hS.2
    rw [div_lt_iff₀ p]
    have := K h hS.1 hS.2 hh
    nlinarith

/-- The size of the inner step `k = g'h + s(h)` is at most `(|g'| + 1)|h|` for small `h`. -/
theorem inner_step (S : Set ℝ) (s : ℝ → ℝ) (g' : ℝ) (hs : Small S s) :
    ∃ δ > 0, ∀ h ∈ S, h ≠ 0 → |h| < δ → |g' * h + s h| ≤ (|g'| + 1) * |h| := by
  obtain ⟨δ, hδ, K⟩ := (small_iff S s).1 hs 1 one_pos
  refine ⟨δ, hδ, fun h hS h0 hh => ?_⟩
  have a := K h hS h0 hh
  have b := abs_add_le (g' * h) (s h)
  rw [abs_mul] at b
  linarith

/-- The claim `m3`. -/
theorem certificate :
    -- an error with `r(0) = 0` is small if and only if `|r(h)| ≤ ε|h|` for all steps near 0
    (∀ (S : Set ℝ) (r : ℝ → ℝ), r 0 = 0 →
      (Small S r ↔ ∀ ε > 0, ∃ δ > 0, ∀ h ∈ S, |h| < δ → |r h| ≤ ε * |h|)) ∧
    -- `c` is the slope of `f` at `x`, on `I`, if and only if the error of `f(x) + ch` is small
    (∀ (I : Set ℝ) (f : ℝ → ℝ) (x c : ℝ), HasDerivWithinAt f c I x ↔
      Small {h | x + h ∈ I} fun h => f (x + h) - (f x + c * h)) ∧
    -- the product: the identity, and the rest is small
    (∀ (S : Set ℝ) (r s : ℝ → ℝ) (f f' g g' : ℝ), Small S r → Small S s →
      (∀ h, (f + f' * h + r h) * (g + g' * h + s h) = f * g + (f' * g + f * g') * h +
        (f' * g' * h ^ 2 + (f + f' * h) * s h + (g + g' * h) * r h + r h * s h)) ∧
      Small S fun h =>
        f' * g' * h ^ 2 + (f + f' * h) * s h + (g + g' * h) * r h + r h * s h) ∧
    -- the chain: `u` is the slope of the outer function, `ρ` its error, `T` its allowed steps
    (∀ (S T : Set ℝ) (s ρ : ℝ → ℝ) (u g' : ℝ), Small S s → Small T ρ → ρ 0 = 0 →
      (∀ h ∈ S, g' * h + s h ∈ T) →
      (∀ h, u * (g' * h + s h) + ρ (g' * h + s h) =
        u * g' * h + (u * s h + ρ (g' * h + s h))) ∧
      (∃ δ > 0, ∀ h ∈ S, h ≠ 0 → |h| < δ → |g' * h + s h| ≤ (|g'| + 1) * |h|) ∧
      Small S fun h => u * s h + ρ (g' * h + s h)) ∧
    -- the sum of two small errors, and a multiple of one, are small
    (∀ (S : Set ℝ) (r s : ℝ → ℝ), Small S r → Small S s →
      (Small S fun h => r h + s h) ∧ ∀ c : ℝ, Small S fun h => c * r h) ∧
    -- sums, multiples, and continuity at the point, on any set `I`
    (∀ (I : Set ℝ) (f g : ℝ → ℝ) (x f' g' : ℝ),
      HasDerivWithinAt f f' I x → HasDerivWithinAt g g' I x →
      HasDerivWithinAt (fun y => f y + g y) (f' + g') I x ∧
      (∀ c : ℝ, HasDerivWithinAt (fun y => c * f y) (c * f') I x) ∧
      ContinuousWithinAt f I x) ∧
    -- the powers, for `n ≥ 1`; `x ^ 0` is constant
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n → HasDerivAt (fun y : ℝ => y ^ n) (n * x ^ (n - 1)) x) ∧
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 0) 0 x) ∧
    -- so every polynomial `a 0 + a 1 * x + ... + a n * x ^ n` has its slope term by term
    ∀ (a : ℕ → ℝ) (n : ℕ) (x : ℝ),
      HasDerivAt (fun y : ℝ => a 0 + ∑ k ∈ Finset.Icc 1 n, a k * y ^ k)
        (∑ k ∈ Finset.Icc 1 n, a k * (k * x ^ (k - 1))) x := by
  refine ⟨?_, ?_, ?_, ?_, fun S r s hr hs =>
    ⟨by simpa [Small, add_div] using Tendsto.add hr hs,
      fun c => by simpa [Small, mul_div_assoc] using Tendsto.const_mul c hr⟩,
    fun I f g x f' g' hf hg =>
    ⟨hf.add hg, fun c => hf.const_mul c, hf.continuousWithinAt⟩,
    fun n x _ => hasDerivAt_pow n x, fun x => by simpa using hasDerivAt_const x (1 : ℝ),
    fun a n x => (HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k x).const_mul (a k)).const_add _⟩
  · intro S r r0
    rw [small_iff]
    refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ =>
      forall₂_congr fun h _ => ⟨fun H hh => ?_, fun H _ hh => H hh⟩
    by_cases h0 : h = 0
    · simp [h0, r0]
    · exact H h0 hh
  · intro I f x c
    rw [small_iff, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    simp only [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff, Real.dist_eq,
      Real.norm_eq_abs, smul_eq_mul, mem_ofPred_eq]
    constructor
    · intro H ε hε
      obtain ⟨δ, hδ, K⟩ := H hε
      refine ⟨δ, hδ, fun h hI _ hh => ?_⟩
      have := K (y := x + h) (by simpa using hh) hI
      rw [add_sub_cancel_left] at this
      rwa [show f (x + h) - (f x + c * h) = f (x + h) - f x - h * c by ring]
    · intro H ε hε
      obtain ⟨δ, hδ, K⟩ := H ε hε
      refine ⟨δ, hδ, fun {y} hy hI => ?_⟩
      by_cases h0 : y - x = 0
      · rw [sub_eq_zero.1 h0]; simp
      have := K (y - x) (by simpa using hI) h0 hy
      rw [add_sub_cancel] at this
      rwa [show f y - f x - (y - x) * c = f y - (f x + c * (y - x)) by ring]
  · intro S r s f f' g g' hr hs
    refine ⟨fun h => by ring, ?_⟩
    have id0 : Tendsto (fun h : ℝ => h) (𝓝[S \ {0}] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have lim := (((id0.const_mul (f' * g')).add
      (((id0.const_mul f').const_add f).mul hs)).add
      (((id0.const_mul g').const_add g).mul hr)).add ((hr.mul hs).mul id0)
    simp only [mul_zero, add_zero] at lim
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h0 : h ≠ 0 := hh.2
    field_simp
  · intro S T s ρ u g' hs hρ ρ0 maps
    refine ⟨fun h => by ring, inner_step S s g' hs, ?_⟩
    rw [small_iff]
    intro ε hε
    have Mp : 0 < |g'| + 1 := by positivity
    have up : 0 < |u| + 1 := by positivity
    -- the outer error, with `ε / (2M)`
    obtain ⟨η, hη, A⟩ := (small_iff T ρ).1 hρ (ε / (2 * (|g'| + 1))) (by positivity)
    obtain ⟨δ₁, h₁, B⟩ := inner_step S s g' hs
    obtain ⟨δ₂, h₂, C⟩ := (small_iff S s).1 hs (ε / (2 * (|u| + 1))) (by positivity)
    refine ⟨min (min δ₁ δ₂) (η / (|g'| + 1)), by positivity, fun h hS h0 hh => ?_⟩
    have b := B h hS h0 (hh.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have c := C h hS h0 (hh.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have d := (lt_div_iff₀ Mp).1 (hh.trans_le (min_le_right _ _))
    have outer : |ρ (g' * h + s h)| ≤ ε / 2 * |h| := by
      by_cases k0 : g' * h + s h = 0
      · rw [k0, ρ0, abs_zero]; positivity
      calc _ ≤ ε / (2 * (|g'| + 1)) * |g' * h + s h| := A _ (maps h hS) k0 (by linarith)
        _ ≤ ε / (2 * (|g'| + 1)) * ((|g'| + 1) * |h|) := by gcongr
        _ = ε / 2 * |h| := by field_simp
    have first : |u * s h| ≤ ε / 2 * |h| := by
      rw [abs_mul]
      calc _ ≤ (|u| + 1) * (ε / (2 * (|u| + 1)) * |h|) := by gcongr; linarith
        _ = ε / 2 * |h| := by field_simp
    have t := abs_add_le (u * s h) (ρ (g' * h + s h))
    linarith

end Arche.Developments.TwoCameras.Claim3
