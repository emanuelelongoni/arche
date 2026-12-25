import Arche.Lessons.Derivatives.Sign

set_option autoImplicit false

open Set Filter Topology Real
open Arche.Lessons.Derivatives.Sign (ripple rippleAway ripples slopeSign)

namespace Arche.Developments.UnderYourFeet.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.deriv.sign.under-your-feet`, stated in the section
"One point alone" (the wobble).

`ripple` is the function `x + 2x² sin(1/x)` of `ana.deriv.false-local-increase.witness`.
-/

/-- As close to 0 as one likes, on the right, the slope is exactly -1. -/
theorem down (δ : ℝ) (hδ : 0 < δ) : ∃ x ∈ Ioo 0 δ, deriv ripple x = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ * (2 * π)))
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have big := (div_lt_iff₀ (by positivity)).mp hn
  exact ⟨1 / (2 * π * n), ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩,
    ripples.2.2.1 n (by exact_mod_cast np)⟩

/-- As close to 0 as one likes, on the right, the slope is exactly 3. -/
theorem up (δ : ℝ) (hδ : 0 < δ) : ∃ x ∈ Ioo 0 δ, deriv ripple x = 3 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (δ * (2 * π)))
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have big := (div_lt_iff₀ (by positivity)).mp hn
  have dp : 0 < δ * π := by positivity
  refine ⟨1 / (n * (2 * π) + π), ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩, ?_⟩
  rw [(rippleAway (by positivity)).deriv, one_div_one_div, add_comm (n * (2 * π)) π, sin_add_nat_mul_two_pi,
    cos_add_nat_mul_two_pi, sin_pi, cos_pi]
  norm_num

/-- The claim `m4`. -/
theorem certificate :
    -- the function
    ripple 0 = 0 ∧ (∀ x, x ≠ 0 → ripple x = x + 2 * x ^ 2 * sin (1 / x)) ∧
    -- the error is at most `2x²`, and the slope at 0 is 1
    (∀ x, |ripple x - x| ≤ 2 * x ^ 2) ∧ HasDerivAt ripple 1 0 ∧
    -- the slope at the other points
    (∀ x, x ≠ 0 → HasDerivAt ripple (1 + 4 * x * sin (1 / x) - 2 * cos (1 / x)) x) ∧
    -- it is -1 at the points `1/(2πn)`
    (∀ n : ℕ, 1 ≤ n → deriv ripple (1 / (2 * π * n)) = -1) ∧
    -- the slope is not continuous at 0
    ¬ ContinuousAt (deriv ripple) 0 ∧
    -- the function rises on no interval around 0, not even weakly
    (∀ a b : ℝ, a < 0 → 0 < b → ¬ MonotoneOn ripple (Ioo a b) ∧ ¬ StrictMonoOn ripple (Ioo a b)) ∧
    -- it goes down between some two points as close to 0 as one likes, on the right of 0
    (∀ δ : ℝ, 0 < δ → ∃ x ∈ Ioo 0 δ, ∃ y ∈ Ioo 0 δ, x < y ∧ ripple y < ripple x) ∧
    -- as close to 0 as one likes the slope takes the values -1 and 3
    (∀ δ : ℝ, 0 < δ → (∃ x ∈ Ioo 0 δ, deriv ripple x = -1) ∧ ∃ x ∈ Ioo 0 δ, deriv ripple x = 3) ∧
    -- and near 0 it stays between `-1 - ε` and `3 + ε`
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| < δ →
      deriv ripple x ∈ Icc (-1 - ε) (3 + ε)) := by
  have falls : ∀ δ : ℝ, 0 < δ → ¬ MonotoneOn ripple (Ioo 0 δ) := by
    intro δ hδ hm
    obtain ⟨x, hx, e⟩ := down δ hδ
    have h := slopeSign hm (by rwa [isOpen_Ioo.interior_eq]) (ripples.1 x)
    rw [e] at h
    norm_num at h
  have weak : ∀ a b : ℝ, a < 0 → 0 < b → ¬ MonotoneOn ripple (Ioo a b) := fun a b ha hb hm =>
    falls b hb (hm.mono (Ioo_subset_Ioo_left ha.le))
  refine ⟨by simp [ripple], fun x _ => rfl, ?_, ripples.2.1, fun x hx => rippleAway hx,
    fun n hn => ripples.2.2.1 n hn, ?_,
    fun a b ha hb => ⟨weak a b ha hb, fun h => weak a b ha hb h.monotoneOn⟩, ?_,
    fun δ hδ => ⟨down δ hδ, up δ hδ⟩, ?_⟩
  · intro x
    rw [show ripple x - x = 2 * x ^ 2 * sin (1 / x) by unfold ripple; ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * x ^ 2)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  · intro hc
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
    obtain ⟨x, hx, e⟩ := down δ hδ
    have := h (show dist x 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2)
    rw [ripples.2.1.deriv, e, Real.dist_eq] at this
    norm_num at this
  · intro δ hδ
    by_contra! h
    refine falls δ hδ fun x hx y hy l => ?_
    rcases l.eq_or_lt with rfl | l
    · exact le_rfl
    · exact h x hx y hy l
  · intro ε hε
    refine ⟨ε / 4, by positivity, fun x hx => ?_⟩
    by_cases h : x = 0
    · subst h
      rw [ripples.2.1.deriv]
      constructor <;> linarith
    rw [(rippleAway h).deriv]
    have small : |x * sin (1 / x)| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    have := abs_le.1 small
    have l := neg_one_le_cos (1 / x)
    have u := cos_le_one (1 / x)
    constructor <;> linarith

end Arche.Developments.UnderYourFeet.Claim4
