import Arche.Lessons.Derivatives.Sign
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.UnderYourFeet.Claim3

open Set Real
open Arche.Lessons.Derivatives

/-!
Certificate for the claim `m3` of `dev.ana.deriv.sign.under-your-feet`, stated in the section "Three
things for nothing".
-/

/-- The difference `e^x - 1 - x`. -/
noncomputable def d (x : ℝ) : ℝ := exp x - 1 - x

/-- The claim `m3`. -/
theorem certificate :
    -- if `f' = f` on the line, then the quotient `f(x) e^(-x)` has the slope 0,
    (∀ f : ℝ → ℝ, (∀ x, HasDerivAt f (f x) x) →
      (∀ x, HasDerivAt (fun x => f x * exp (-x)) 0 x) ∧
      -- and `f(x) = c e^x` with `c = f(0)`
      ∀ x, f x = f 0 * exp x) ∧
    -- each of these functions is its own slope, and `c` is its value at 0
    (∀ c x : ℝ, HasDerivAt (fun x => c * exp x) (c * exp x) x ∧ c * exp 0 = c) ∧
    -- the inequality, with equality only at 0
    (∀ x : ℝ, 1 + x ≤ exp x) ∧ (∀ x : ℝ, exp x = 1 + x ↔ x = 0) ∧
    -- the slope of `e^x - 1 - x` and its sign
    (∀ x, HasDerivAt d (exp x - 1) x) ∧
    (∀ x : ℝ, (0 < x → 0 < exp x - 1) ∧ (x < 0 → exp x - 1 < 0)) ∧
    -- so it falls until 0, rises from there, and is smallest at 0, with the value 0
    StrictAntiOn d (Iic 0) ∧ StrictMonoOn d (Ici 0) ∧ d 0 = 0 ∧ ∀ x, d 0 ≤ d x := by
  have dd : ∀ x, HasDerivAt d (exp x - 1) x := fun x =>
    ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)
  have s : ∀ x : ℝ, (0 < x → 0 < exp x - 1) ∧ (x < 0 → exp x - 1 < 0) := fun x =>
    ⟨fun h => sub_pos.2 (one_lt_exp_iff.2 h), fun h => sub_neg.2 (exp_lt_one_iff.2 h)⟩
  have cont : Continuous d := continuous_iff_continuousAt.2 fun x => (dd x).continuousAt
  have fall : StrictAntiOn d (Iic 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic 0) cont.continuousOn fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(dd x).deriv]
    exact (s x).2 hx
  have rise : StrictMonoOn d (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) cont.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(dd x).deriv]
    exact (s x).1 hx
  have d0 : d 0 = 0 := by simp [d]
  have lt : ∀ x, x ≠ 0 → d 0 < d x := fun x hx => by
    rcases hx.lt_or_gt with h | h
    · exact fall h.le self_mem_Iic h
    · exact rise self_mem_Ici h.le h
  have le : ∀ x, d 0 ≤ d x := fun x => by
    by_cases h : x = 0
    · rw [h]
    · exact (lt x h).le
  refine ⟨fun f hf => ?_, fun c x => ⟨(Real.hasDerivAt_exp x).const_mul c, by simp⟩, fun x => ?_,
    fun x => ⟨fun h => ?_, fun h => by simp [h]⟩, dd, s, fall, rise, d0, le⟩
  · have q : ∀ x, HasDerivAt (fun x => f x * exp (-x)) 0 x := fun x => by
      convert (hf x).mul (hasDerivAt_id' x).neg.exp using 1
      ring
    refine ⟨q, fun x => ?_⟩
    have := (Sign.sign ordConnected_univ
      (fun x _ => (q x).continuousAt.continuousWithinAt)
      fun x _ => (q x).differentiableAt).1 (fun x _ => (q x).deriv) x trivial 0 trivial
    simp only [neg_zero, exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  · have := le x
    rw [d0, d] at this
    linarith
  · by_contra hx
    have := lt x hx
    rw [d0, d, h] at this
    linarith

end Arche.Developments.UnderYourFeet.Claim3
