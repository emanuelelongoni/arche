import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhatAMapForgets.Claim3

/-!
Certificate for the claim `m3` of `dev.set.maps.quotient.what-a-map-forgets`: the pause on the
remainders of the powers of `2` on division by `3`.
-/

/-- Since `2 ^ 2 = 3 + 1`, multiplying by `2 ^ 2` does not change the remainder. -/
theorem step (x : ℕ) : 2 ^ (x + 2) % 3 = 2 ^ x % 3 := by
  rw [pow_add]
  omega

theorem even_power (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, step, ih]

theorem odd_power (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  have := even_power k
  rw [pow_succ]
  omega

/-- The claim `m3`. -/
theorem certificate :
    -- `1` and `4` have the same remainder, `2 ^ 1` and `2 ^ 4` have not
    (1 % 3 = 4 % 3 ∧ 2 ^ 1 % 3 = 2 ∧ 2 ^ 4 % 3 = 1) ∧
    -- so no rule finds the remainder of `2 ^ x` from the remainder of `x`
    (¬ ∃ g : ℕ → ℕ, ∀ x, g (x % 3) = 2 ^ x % 3) ∧
    -- the remainder for even and for odd `x`
    (∀ x : ℕ, Even x → 2 ^ x % 3 = 1) ∧
    (∀ x : ℕ, Odd x → 2 ^ x % 3 = 2) ∧
    -- equal remainders exactly for equal parity
    ∀ x y : ℕ, 2 ^ x % 3 = 2 ^ y % 3 ↔ (Even x ↔ Even y) := by
  have even : ∀ x : ℕ, Even x → 2 ^ x % 3 = 1 := by
    intro x h
    obtain ⟨k, rfl⟩ := h.two_dvd
    exact even_power k
  have odd : ∀ x : ℕ, Odd x → 2 ^ x % 3 = 2 := by
    rintro _ ⟨k, rfl⟩
    exact odd_power k
  refine ⟨by decide, ?_, even, odd, fun x y => ?_⟩
  · rintro ⟨g, hg⟩
    exact absurd ((hg 1).symm.trans (hg 4)) (by decide)
  · rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy
    · simp [even x hx, even y hy, hx, hy]
    · simp [even x hx, odd y hy, hx, Nat.not_even_iff_odd.2 hy]
    · simp [odd x hx, even y hy, hy, Nat.not_even_iff_odd.2 hx]
    · simp [odd x hx, odd y hy, Nat.not_even_iff_odd.2 hx, Nat.not_even_iff_odd.2 hy]

end Arche.Developments.WhatAMapForgets.Claim3
