import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"What else follows", under "There are fractions everywhere".
-/

/-- The claim `m8`. -/
theorem certificate :
    -- the fractions below a number decide which number it is
    (∀ x y : ℝ, (∀ r : ℚ, (r : ℝ) < x ↔ (r : ℝ) < y) → x = y) ∧
    -- every real number is the least upper bound of the fractions below it
    (∀ x : ℝ, IsLUB {y : ℝ | ∃ r : ℚ, (r : ℝ) = y ∧ (r : ℝ) < x} x) := by
  constructor
  · intro x y h
    rcases lt_trichotomy x y with l | e | l
    · obtain ⟨r, a, b⟩ := exists_rat_btwn l
      exact absurd ((h r).2 b) (not_lt.2 a.le)
    · exact e
    · obtain ⟨r, a, b⟩ := exists_rat_btwn l
      exact absurd ((h r).1 b) (not_lt.2 a.le)
  · intro x
    constructor
    · rintro _ ⟨r, rfl, h⟩
      exact h.le
    · intro b hb
      by_contra l
      obtain ⟨r, a, c⟩ := exists_rat_btwn (not_le.1 l)
      exact absurd (hb ⟨r, rfl, c⟩) (not_le.2 a)

end Arche.Developments.MissingBorder.Claim8
