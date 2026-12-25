import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RepeatingAStep.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.contract.banach.repeating-a-step`, stated in the solution of
the problem "Build a step".
-/

/-- The step `(1 - x³)/5`. -/
noncomputable def T (x : ℝ) : ℝ := (1 - x ^ 3) / 5

/-- The claim `m6`. -/
theorem certificate :
    -- `T` maps the numbers from 0 to 1 into themselves
    (∀ x ∈ Set.Icc (0 : ℝ) 1, T x ∈ Set.Icc (0 : ℝ) 1) ∧
    -- and is a contraction there with the factor 3/5
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |T x - T y| ≤ 3 / 5 * |x - y|) ∧
    -- it leaves alone exactly the solutions of the equation
    (∀ x : ℝ, T x = x ↔ x ^ 3 + 5 * x = 1) ∧
    -- the number under the cube root in the other attempt
    (∀ x : ℝ, 1 / 5 < x → 1 - 5 * x < 0) := by
  refine ⟨?_, ?_, fun x => ?_, fun x hx => by linarith⟩
  · rintro x ⟨h0, h1⟩
    have a : 0 ≤ x ^ 3 := pow_nonneg h0 3
    have b : x ^ 3 ≤ 1 := pow_le_one₀ h0 h1
    constructor <;> unfold T <;> linarith
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    have e : T x - T y = -((x - y) * ((x ^ 2 + x * y + y ^ 2) / 5)) := by unfold T; ring
    have nn : 0 ≤ (x ^ 2 + x * y + y ^ 2) / 5 := by positivity
    have le : (x ^ 2 + x * y + y ^ 2) / 5 ≤ 3 / 5 := by nlinarith
    rw [e, abs_neg, abs_mul, abs_of_nonneg nn, mul_comm]
    exact mul_le_mul_of_nonneg_right le (abs_nonneg _)
  · unfold T
    constructor <;> intro h <;> linarith

end Arche.Developments.RepeatingAStep.Claim6
