import Arche.Lessons.First.W5Linearise.Antiderivatives

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
exercise "From ball to ball".
-/

namespace Arche.Developments.TwoAltimeters.Claim3

open Set
open Arche.Lessons.First.W5Linearise
open Arche.Lessons.First.W5Linearise.Growth (Connected constant_on_ball part_c)
open Arche.Lessons.First.W5Linearise.Antiderivatives (step step_derivative false_zero)

/-- The claim `m3`. `Connected U` says that `U` is not made of two non-empty open sets without a common
point. `step` has the value 0 to the left of 0 and 1 to the right. -/
theorem certificate :
    (∀ {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set V} {f : V → W}, IsOpen U →
      (∀ x ∈ U, HasFDerivAt f (0 : V →L[𝕜] W) x) →
      -- `f` is constant on each ball in `U`
      (∀ (x : V) (r : ℝ), Metric.ball x r ⊆ U → ∀ y ∈ Metric.ball x r, ∀ z ∈ Metric.ball x r,
        f y = f z) ∧
      -- the two sets are open
      (∀ a ∈ U, IsOpen {x ∈ U | f x = f a} ∧ IsOpen {x ∈ U | f x ≠ f a}) ∧
      -- on a connected `U` the map is constant
      (Connected U → ∀ x ∈ U, ∀ y ∈ U, f x = f y)) ∧
    -- the step function on the numbers except 0
    (IsOpen {x : ℝ | x ≠ 0} ∧ (∀ x < 0, step x = 0) ∧ (∀ x > 0, step x = 1) ∧
      (∀ x : ℝ, x ≠ 0 → HasDerivAt step 0 x) ∧ step (-1) ≠ step 1) ∧
    -- the functions with the slope `1/x`
    (∀ F : ℝ → ℝ, (∀ x : ℝ, x ≠ 0 → HasDerivAt F (1 / x) x) ↔
      ∃ c d : ℝ, (∀ x > 0, F x = Real.log x + c) ∧ ∀ x < 0, F x = Real.log (-x) + d) := by
  refine ⟨fun hU hf => ⟨fun x r hb y hy z hz => (constant_on_ball hf hb hy).trans
      (constant_on_ball hf hb hz).symm, fun a _ => ⟨?_, ?_⟩,
      fun hc x hx y hy => part_c hU hc hf y hy x hx⟩,
    ⟨isOpen_ne, fun x hx => ite_eq_left hx, fun x hx => ite_eq_right (not_lt.2 hx.le),
      fun x hx => step_derivative hx, false_zero.1.2.2⟩, fun F => ?_⟩
  · refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx.1
    exact ⟨r, hr, fun y hy => ⟨hb hy, (constant_on_ball hf hb hy).trans hx.2⟩⟩
  · refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU x hx.1
    exact ⟨r, hr, fun y hy => ⟨hb hy, fun h => hx.2 ((constant_on_ball hf hb hy).symm.trans h)⟩⟩
  · rw [false_zero.2.2.2.2 F]
    constructor
    · rintro ⟨c, d, hneg, hpos⟩
      exact ⟨d, c, fun x hx => by rw [hpos x hx, abs_of_pos hx],
        fun x hx => by rw [hneg x hx, abs_of_neg hx]⟩
    · rintro ⟨c, d, hpos, hneg⟩
      exact ⟨d, c, fun x hx => by rw [hneg x hx, abs_of_neg hx],
        fun x hx => by rw [hpos x hx, abs_of_pos hx]⟩

end Arche.Developments.TwoAltimeters.Claim3
