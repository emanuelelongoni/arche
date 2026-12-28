import Arche.Lessons.Descriptions
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace Arche.Developments.TwoWaysNotBald.Claim3

/-!
Certificate for the claim `m3` of `dev.phil.absent.denial.two-ways-not-bald`: the problem "The
solution is not positive", about the real solutions of `x ^ 2 = a`.
-/

open Arche.Lessons.Descriptions

/-- The claim `m3`. -/
theorem certificate :
    -- the solutions for negative, positive and zero `a`
    (∀ a : ℝ, a < 0 → ∀ x : ℝ, x ^ 2 ≠ a) ∧
    (∀ a : ℝ, 0 < a → √a ≠ -√a ∧ ∀ x : ℝ, x ^ 2 = a ↔ x = √a ∨ x = -√a) ∧
    (∀ x : ℝ, x ^ 2 = 0 ↔ x = 0) ∧
    -- exactly one real number is a solution only for `a = 0`
    (∀ a : ℝ, ExactlyOne (fun x : ℝ => x ^ 2 = a) ↔ a = 0) ∧
    -- "the solution is positive" is true for no `a`
    (∀ a : ℝ, ¬ The (fun x : ℝ => x ^ 2 = a) (fun x => 0 < x)) ∧
    -- its narrow denial is true exactly for `a = 0`
    (∀ a : ℝ, Narrow (fun x : ℝ => x ^ 2 = a) (fun x => 0 < x) ↔ a = 0) ∧
    -- its wide denial is true for every `a`
    ∀ a : ℝ, Wide (fun x : ℝ => x ^ 2 = a) (fun x => 0 < x) := by
  have neg : ∀ a : ℝ, a < 0 → ∀ x : ℝ, x ^ 2 ≠ a := fun a ha x hx => by
    have := sq_nonneg x
    linarith
  have pos : ∀ a : ℝ, 0 < a → √a ≠ -√a ∧ ∀ x : ℝ, x ^ 2 = a ↔ x = √a ∨ x = -√a := by
    intro a ha
    have hs := Real.sqrt_pos.2 ha
    refine ⟨fun h => by linarith, fun x => ?_⟩
    rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt ha.le]
  have zero : ∀ x : ℝ, x ^ 2 = 0 ↔ x = 0 := fun x => sq_eq_zero_iff
  have one : ∀ a : ℝ, ExactlyOne (fun x : ℝ => x ^ 2 = a) ↔ a = 0 := by
    intro a
    constructor
    · intro h
      rcases lt_trichotomy a 0 with ha | ha | ha
      · obtain ⟨x, hx, -⟩ := h
        exact absurd hx (neg a ha x)
      · exact ha
      · exact absurd h (not_exactlyOne_of_two (((pos a ha).2 _).2 (.inl rfl))
          (((pos a ha).2 _).2 (.inr rfl)) (pos a ha).1)
    · rintro rfl
      exact ⟨0, (zero 0).2 rfl, fun y => (zero y).1⟩
  have no : ∀ a : ℝ, ¬ The (fun x : ℝ => x ^ 2 = a) (fun x => 0 < x) := by
    intro a h
    obtain rfl := (one a).1 h.exactlyOne
    exact lt_irrefl _ ((the_iff_of_only (F := fun x : ℝ => x ^ 2 = 0) ((zero 0).2 rfl)
      (fun y => (zero y).1) _).1 h)
  refine ⟨neg, pos, zero, one, no, fun a => ⟨fun h => (one a).1 h.exactlyOne, ?_⟩, no⟩
  rintro rfl
  exact (narrow_iff_of_only (F := fun x : ℝ => x ^ 2 = 0) ((zero 0).2 rfl)
    (fun y => (zero y).1) _).2 (lt_irrefl _)

end Arche.Developments.TwoWaysNotBald.Claim3
