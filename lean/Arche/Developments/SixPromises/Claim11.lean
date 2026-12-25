import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"Only one": the fractions below a sum and below a product.
-/

/-- The claim `m11`, for every Archimedean ordered field `K`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] :
    -- the fractions below `x + y` are the sums of a fraction below `x` and a fraction below `y`
    (∀ (x y : K) (r : ℚ), (r : K) < x + y ↔ ∃ s t : ℚ, (s : K) < x ∧ (t : K) < y ∧ r = s + t) ∧
    -- the same for products of positive numbers and positive fractions
    (∀ (x y : K) (r : ℚ), 0 < x → 0 < y → 0 < r →
      ((r : K) < x * y ↔ ∃ s t : ℚ, 0 < s ∧ 0 < t ∧ (s : K) < x ∧ (t : K) < y ∧ r = s * t)) := by
  constructor
  · intro x y r
    constructor
    · intro h
      obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show (r : K) - y < x by linarith)
      exact ⟨s, r - s, h2, by push_cast; linarith, by ring⟩
    · rintro ⟨s, t, hs, ht, rfl⟩
      push_cast
      linarith
  · intro x y r hx hy hr
    have hr' : (0 : K) < r := by exact_mod_cast hr
    constructor
    · intro h
      obtain ⟨s, h1, h2⟩ := exists_rat_btwn (show (r : K) / y < x by rwa [div_lt_iff₀ hy])
      have sp' : (0 : K) < s := (div_pos hr' hy).trans h1
      have sp : 0 < s := by exact_mod_cast sp'
      refine ⟨s, r / s, sp, div_pos hr sp, h2, ?_, by field_simp⟩
      rw [div_lt_iff₀ hy] at h1
      push_cast
      rw [div_lt_iff₀ sp']
      linarith
    · rintro ⟨s, t, sp, tp, hs, ht, rfl⟩
      push_cast
      have sp' : (0 : K) < s := by exact_mod_cast sp
      exact mul_lt_mul'' hs ht sp'.le (by exact_mod_cast tp.le)

end Arche.Developments.SixPromises.Claim11
