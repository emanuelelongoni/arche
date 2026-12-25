import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.contract.picard.one-future`, stated in
the section "What is a state?".
-/

open Set Filter Topology Function
open Arche.Lessons.Contractions

/-- The claim `m10`. Here `pair x v` is the point `(x, v)` of the plane, and `spring` is the map
`(x, v) ↦ (v, -x)`. -/
theorem certificate :
    -- two films of the weight: `x' = v` and `v' = -x`
    ((∀ t, HasDerivAt Real.sin (Real.cos t) t ∧ HasDerivAt Real.cos (-Real.sin t) t) ∧
      ∀ t, HasDerivAt (fun t => -Real.sin t) (-Real.cos t) t ∧
        HasDerivAt (fun t => -Real.cos t) (-(-Real.sin t)) t) ∧
    -- they meet at the time `0` and are different
    (Real.sin 0 = -Real.sin 0 ∧ ∃ t, Real.sin t ≠ -Real.sin t) ∧
    -- the law for the pairs keeps all distances
    ((∀ x v : ℝ, spring (pair x v) = pair v (-x)) ∧
      (∀ x v : ℝ, ‖pair x v‖ = √(x ^ 2 + v ^ 2)) ∧ ∀ p q, ‖spring p - spring q‖ = ‖p - q‖) ∧
    -- the two walks of the pair
    (∀ t, HasDerivAt (fun t => pair (Real.sin t) (Real.cos t))
        (spring (pair (Real.sin t) (Real.cos t))) t ∧
      HasDerivAt (fun t => pair (-Real.sin t) (-Real.cos t))
        (spring (pair (-Real.sin t) (-Real.cos t))) t ∧
      ‖pair (Real.sin t) (Real.cos t)‖ = 1 ∧ ‖pair (-Real.sin t) (-Real.cos t)‖ = 1 ∧
      pair (-Real.sin t) (-Real.cos t) = -pair (Real.sin t) (Real.cos t)) := by
  have a (t : ℝ) := Real.hasDerivAt_sin t
  have b (t : ℝ) := Real.hasDerivAt_cos t
  refine ⟨⟨fun t => ⟨a t, b t⟩, fun t => ⟨(a t).fun_neg, (b t).fun_neg⟩⟩,
    ⟨by simp, Real.pi / 2, by norm_num⟩, ⟨spring_pair, norm_pair, spring_isometry⟩, fun t => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [spring_pair]; exact hasDerivAt_pair (a t) (b t)
  · rw [spring_pair]; exact hasDerivAt_pair (a t).fun_neg (b t).fun_neg
  · rw [norm_pair, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · rw [norm_pair, neg_sq, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · ext i; fin_cases i <;> simp [pair]

end Arche.Developments.OneFuture.Claim10
