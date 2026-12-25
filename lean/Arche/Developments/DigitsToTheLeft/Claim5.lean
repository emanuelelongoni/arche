import Arche.Lessons.First.W8Digits.Seven

/-!
Certificate for the claim `m5` of `dev.nt.digits.expansion.digits-to-the-left`, stated in the section
"An equation that the fractions cannot solve".
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim5

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Digits.Expansion

/-- The claim `m5`. -/
theorem certificate :
    -- a solution modulo 7 ^ n is continued by exactly one digit t
    (∀ (r : ℤ) (n : ℕ), 1 ≤ n → r ^ 2 ≡ 2 [ZMOD 7 ^ n] →
      ∃! t : ℤ, (0 ≤ t ∧ t ≤ 6) ∧ (r + 7 ^ n * t) ^ 2 ≡ 2 [ZMOD 7 ^ (n + 1)]) ∧
    -- the solutions of x ^ 2 = 2 are exactly two numbers x and -x
    (∃ x : Adic 7, x ≠ -x ∧ (∀ y : Adic 7, y ^ 2 = 2 ↔ y = x ∨ y = -x) ∧
      -- the remainders of x modulo 7, …, 7 ^ 5
      (rem x 1 = 3 ∧ rem x 2 = 10 ∧ rem x 3 = 108 ∧ rem x 4 = 2166 ∧ rem x 5 = 4567) ∧
      -- the digits of x from the right
      (∀ a, IsExpansion x a → a 0 = 3 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 1) ∧
      -- the digits of -x from the right
      (∀ a, IsExpansion (-x) a → a 0 = 4 ∧ a 1 = 5 ∧ a 2 = 4 ∧ a 3 = 0 ∧ a 4 = 5)) ∧
    -- no number has the square 3
    ¬ ∃ y : Adic 7, y ^ 2 = 3 := by
  obtain ⟨⟨x, ⟨hx, h1⟩, -⟩, all, -, three⟩ := Seven.seven
  obtain ⟨⟨h2, h3, h4, h5⟩, dx, dn, ⟨ne, two⟩, -⟩ := all x hx h1
  refine ⟨fun r n hn h => ?_, ⟨x, ne.symm, two, ⟨h1, h2, h3, h4, h5⟩, fun a ha => ?_,
    fun a ha => ?_⟩, three⟩
  · obtain ⟨t, ⟨ht, e⟩, u⟩ := Seven.continued hn h
    exact ⟨t, ⟨by omega, e⟩, fun s hs => u s ⟨by omega, hs.2⟩⟩
  · obtain ⟨a4, a3, a2, a1, a0⟩ := dx a ha
    exact ⟨a0, a1, a2, a3, a4⟩
  · obtain ⟨a4, a3, a2, a1, a0⟩ := dn a ha
    exact ⟨a0, a1, a2, a3, a4⟩

end Arche.Developments.DigitsToTheLeft.Claim5
