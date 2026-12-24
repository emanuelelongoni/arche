import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.ProductByArrows.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.products.comparison.known-by-arrows`, stated in the
opening and in the section "Two readings".

`n % k` is the remainder of `n` on division by `k`. The two digits of a number `n` from 0 to 99 are
`n / 10` (division without remainder) and `n % 10`.
-/

/-- The twelve pairs of a remainder by 2 and a remainder by 6. -/
def pairs : Finset (ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range 6

/-- The numbers from 0 to 11 that have the pair `c` of remainders by 2 and by 6. -/
def numbersWith (c : ℕ × ℕ) : Finset ℕ := {n ∈ Finset.range 12 | (n % 2, n % 6) = c}

/-- The claim `m1`. -/
theorem certificate :
    -- numbers from 0 to 5: every pair of a remainder by 2 and a remainder by 3 belongs to exactly
    -- one of them
    (∀ r < 2, ∀ s < 3, ∃! n : ℕ, n ≤ 5 ∧ n % 2 = r ∧ n % 3 = s) ∧
    -- and (1, 2) belongs to 5 and to no other
    (∀ n : ℕ, n ≤ 5 → ((n % 2 = 1 ∧ n % 3 = 2) ↔ n = 5)) ∧
    -- numbers from 0 to 11: the remainders by 2 and by 6 are both 0 exactly for 0 and for 6
    (∀ n : ℕ, n ≤ 11 → ((n % 2 = 0 ∧ n % 6 = 0) ↔ n = 0 ∨ n = 6)) ∧
    -- no number has the remainders 0 and 1
    (¬ ∃ n : ℕ, n ≤ 11 ∧ n % 2 = 0 ∧ n % 6 = 1) ∧
    -- there are twelve pairs, exactly six of them occur, and each of these for exactly two numbers
    pairs.card = 12 ∧
    {c ∈ pairs | (numbersWith c).Nonempty}.card = 6 ∧
    (∀ c ∈ pairs, (numbersWith c).Nonempty → (numbersWith c).card = 2) ∧
    -- numbers from 0 to 99: every pair of digits belongs to exactly one of them
    (∀ t < 10, ∀ u < 10, ∃! n : ℕ, n ≤ 99 ∧ n / 10 = t ∧ n % 10 = u) := by
  refine ⟨fun r hr s hs => ⟨(3 * r + 4 * s) % 6, ?_, ?_⟩, by omega, by omega, by omega,
    by decide, by decide, by decide, fun t ht u hu => ⟨10 * t + u, ?_, ?_⟩⟩
  · change _ ∧ _ ∧ _
    omega
  · rintro n ⟨h1, h2, h3⟩
    omega
  · change _ ∧ _ ∧ _
    omega
  · rintro n ⟨h1, h2, h3⟩
    omega

end Arche.Developments.ProductByArrows.Claim1
