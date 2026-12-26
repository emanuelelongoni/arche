import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Axes

def f (x y : ℝ) := x^2 + x*y + y^2 - 4*x - 6*y

theorem two_steps :
    (∀ x y : ℝ, (∀ t, f x y ≤ f t y) ↔ 2*x + y = 4) ∧
    (∀ x y : ℝ, (∀ t, f x y ≤ f x t) ↔ x + 2*y = 6) ∧
    (∀ x, f x 0 = x^2 - 4*x ∧ ((∀ t, f x 0 ≤ f t 0) ↔ x = 2)) ∧
    (∀ y, f 2 y = y^2 - 4*y - 4 ∧ ((∀ t, f 2 y ≤ f 2 t) ↔ y = 2)) ∧
    f 2 0 = -4 ∧ f 2 2 = -8 ∧ f 0 0 - f 2 2 = 8 := by
  have a (x y : ℝ) : (∀ t, f x y ≤ f t y) ↔ 2*x + y = 4 := by
    constructor
    · intro h
      have e : (2*x + y - 4)^2 = 0 := by
        have l := h ((4-y)/2)
        unfold f at l
        nlinarith [sq_nonneg (2*x + y - 4)]
      rw [sq_eq_zero_iff, sub_eq_zero] at e
      exact e
    · intro e t
      unfold f
      nlinarith [congrArg (fun z => z*(x-t)) e, sq_nonneg (x-t)]
  have b (x y : ℝ) : (∀ t, f x y ≤ f x t) ↔ x + 2*y = 6 := by
    constructor
    · intro h
      have e : (x + 2*y - 6)^2 = 0 := by
        have l := h ((6-x)/2)
        unfold f at l
        nlinarith [sq_nonneg (x + 2*y - 6)]
      rw [sq_eq_zero_iff, sub_eq_zero] at e
      exact e
    · intro e t
      unfold f
      nlinarith [congrArg (fun z => z*(y-t)) e, sq_nonneg (y-t)]
  refine ⟨a, b, fun x => ⟨by unfold f; ring, ?_⟩, fun y => ⟨by unfold f; ring, ?_⟩,
    by norm_num [f], by norm_num [f], by norm_num [f]⟩
  · rw [a]; constructor <;> intro <;> linarith
  · rw [b]; constructor <;> intro <;> linarith

end Arche.Lessons.Astra.ClaimsDevLinNumericDescentNarrowValley2.Axes
