import Mathlib
open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Direct

open scoped RealInnerProductSpace
/-- ana.variations.direct.proof, step 2. Lower bound along any weakly converging
sequence with convergent potential term and total action. -/
theorem lowerBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {u : ℕ → E} {A : ℕ → ℝ} {a m : ℝ}
    (weak : ∀ w : E, Tendsto (fun k => inner ℝ (u k) w) atTop (𝓝 (inner ℝ v w)))
    (potential : Tendsto A atTop (𝓝 a))
    (action : Tendsto (fun k => ‖u k‖^2 / 2 + A k) atTop (𝓝 m)) :
    ‖v‖^2 / 2 + a ≤ m := by
  have limit := ((weak v).sub (tendsto_const_nhds (x := ‖v‖^2 / 2))).add potential
  rw [real_inner_self_eq_norm_sq] at limit
  have bound : ‖v‖^2 - ‖v‖^2 / 2 + a ≤ m := by
    apply le_of_tendsto_of_tendsto limit action
    filter_upwards with k
    change inner ℝ (u k) v - ‖v‖^2 / 2 + A k ≤ _
    have cs := real_inner_le_norm (u k) v
    nlinarith [sq_nonneg (‖u k‖ - ‖v‖)]
  linarith
end Arche.Lessons.Variations.Direct
