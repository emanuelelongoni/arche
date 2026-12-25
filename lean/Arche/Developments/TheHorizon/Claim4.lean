import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.near.completion.the-horizon`, stated in the margin note
to "uniformly continuous".
-/

namespace Arche.Developments.TheHorizon.Claim4

/-- The claim `m4`. -/
theorem certificate :
    -- on the rationals the square is not uniformly continuous
    ¬ UniformContinuous (fun x : ℚ => ((x ^ 2 : ℚ) : ℝ)) ∧
    -- it has a continuous extension to the real numbers, and only one
    ∃! F : ℝ → ℝ, Continuous F ∧ ∀ x : ℚ, F x = ((x ^ 2 : ℚ) : ℝ) := by
  constructor
  · intro h
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1 h 1 one_pos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    -- the points `n + 1` and `n + 1 + 1/(n + 1)`
    have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have := @H ((n : ℚ) + 1 + 1 / ((n : ℚ) + 1)) ((n : ℚ) + 1) (by
      rw [Rat.dist_eq]
      push_cast
      rwa [add_sub_cancel_left, abs_of_pos (by positivity)])
    rw [Real.dist_eq] at this
    push_cast at this
    have e : ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1)) ^ 2 - ((n : ℝ) + 1) ^ 2 =
        2 + (1 / ((n : ℝ) + 1)) ^ 2 := by
      field_simp
      ring
    rw [e, abs_of_pos (by positivity)] at this
    linarith [sq_nonneg (1 / ((n : ℝ) + 1))]
  · refine ⟨fun x => x ^ 2, ⟨continuous_pow 2, fun x => by push_cast; rfl⟩, ?_⟩
    rintro G ⟨cG, eG⟩
    refine Rat.denseRange_cast.equalizer cG (continuous_pow 2) (funext fun x => ?_)
    simp only [Function.comp_apply, eG]
    push_cast
    rfl

end Arche.Developments.TheHorizon.Claim4
