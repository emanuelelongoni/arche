import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.infinity.height.two-rails`, stated in the section
"Equations lose their constant". A vector of `ℝ³` is written `(h, x, y)`, and `ℝ ∙ w` is the set of
the multiples of `w`.
-/

/-- The claim `m4`. -/
theorem certificate :
    -- for `h ≠ 0` the point `(x/h, y/h)` is on `3x + 2y = 7` exactly if `3x + 2y = 7h`
    (∀ h x y : ℝ, h ≠ 0 → (3 * (x / h) + 2 * (y / h) = 7 ↔ 3 * x + 2 * y = 7 * h)) ∧
    -- for `h = 0` the equation says `3x + 2y = 0`, and the solutions are the multiples of `(2, -3)`
    (∀ x y : ℝ, (3 * x + 2 * y = 7 * 0 ↔ 3 * x + 2 * y = 0) ∧
      (3 * x + 2 * y = 0 ↔ (x, y) ∈ ℝ ∙ ((2, -3) : ℝ × ℝ))) ∧
    -- the common solutions of both equations are the multiples of `(0, 2, -3)`
    {w : ℝ × ℝ × ℝ | 3 * w.2.1 + 2 * w.2.2 = 7 * w.1 ∧ 3 * w.2.1 + 2 * w.2.2 = w.1} =
      (ℝ ∙ ((0, 2, -3) : ℝ × ℝ × ℝ) : Submodule ℝ (ℝ × ℝ × ℝ)) ∧
    -- the equation respects factors: with `(h, x, y)` every multiple is a solution, and for a
    -- factor `t ≠ 0` the two vectors are solutions or not together
    (∀ t h x y : ℝ, (3 * x + 2 * y = 7 * h → 3 * (t * x) + 2 * (t * y) = 7 * (t * h)) ∧
      (t ≠ 0 → (3 * (t * x) + 2 * (t * y) = 7 * (t * h) ↔ 3 * x + 2 * y = 7 * h))) := by
  refine ⟨fun h x y hh => ?_, fun x y => ⟨by rw [mul_zero], ?_⟩, ?_, fun t h x y => ⟨?_, ?_⟩⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hh]
  · rw [Submodule.mem_span_singleton]
    constructor
    · intro e
      exact ⟨x / 2, by ext <;> simp; linarith⟩
    · rintro ⟨a, ha⟩
      have h1 : a * 2 = x := congrArg Prod.fst ha
      have h2 : a * -3 = y := congrArg Prod.snd ha
      linarith
  · ext ⟨h, x, y⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h1 : 3 * x + 2 * y = 7 * h, h2 : 3 * x + 2 * y = h⟩
      exact ⟨x / 2, by ext <;> simp <;> linarith⟩
    · rintro ⟨a, ha⟩
      have h0 : a * 0 = h := congrArg Prod.fst ha
      have h1 : a * 2 = x := congrArg (fun w => w.2.1) ha
      have h2 : a * -3 = y := congrArg (fun w => w.2.2) ha
      constructor <;> change 3 * x + 2 * y = _ <;> linarith
  · intro e
    linear_combination t * e
  · intro ht
    constructor
    · intro e
      exact mul_left_cancel₀ ht (by linear_combination e)
    · intro e
      linear_combination t * e

end Arche.Developments.TwoRails.Claim4
