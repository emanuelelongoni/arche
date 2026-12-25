import Arche.Lessons.Next.N1Cancel.WrongFormula

set_option autoImplicit false

namespace Arche.Developments.ALostMark.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.cancel.power-additive.a-lost-mark`, stated under
"When the wrong formula is a law".
-/

open Arche.Lessons.Next.N1Cancel.WrongFormula

universe w

/-- The claim `m5`. The first part speaks of the commutative rings of any universe, the second of
every ring of characteristic `0`, commutative or not. -/
theorem certificate :
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      ((∀ (R : Type w) [CommRing R] [CharP R m] (a b : R), (a + b) ^ n = a ^ n + b ^ n) ↔
        m.Prime ∧ ∃ k, 1 ≤ k ∧ n = m ^ k)) ∧
    (∀ (R : Type*) [Ring R] [CharP R 0] (n : ℕ), 2 ≤ n → (1 + 1 : R) ^ n ≠ 1 + 1) := by
  refine ⟨fun m n hm hn => (power_additive.{w} n hn).1 m hm, fun R _ _ n hn h => ?_⟩
  have := CharP.charP_to_charZero R
  have h1 : (2 : ℕ) ^ n = 2 := by
    rw [one_add_one_eq_two] at h
    exact_mod_cast h
  have h2 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

end Arche.Developments.ALostMark.Claim5
