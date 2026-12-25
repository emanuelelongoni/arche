import Mathlib.Data.Int.ModEq

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim8

/-!
Certificate for the claim `m8` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the problem "When three squares are not enough".
-/

/-- A square is 0, 1 or 4 modulo 8. -/
theorem sq_mod_eight (x : ℤ) :
    x ^ 2 ≡ 0 [ZMOD 8] ∨ x ^ 2 ≡ 1 [ZMOD 8] ∨ x ^ 2 ≡ 4 [ZMOD 8] := by
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨
      x % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [Int.ModEq, pow_two, Int.mul_emod, h]

/-- The claim `m8`. -/
theorem certificate :
    -- a square of an integer is 0, 1 or 4 modulo 8
    (∀ x : ℤ, x ^ 2 ≡ 0 [ZMOD 8] ∨ x ^ 2 ≡ 1 [ZMOD 8] ∨ x ^ 2 ≡ 4 [ZMOD 8]) ∧
    -- no integer congruent to 7 modulo 8 is a sum of three squares
    (∀ n : ℤ, n ≡ 7 [ZMOD 8] → ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) ∧
    -- the four examples
    ((7 : ℤ) ≡ 7 [ZMOD 8] ∧ (15 : ℤ) ≡ 7 [ZMOD 8] ∧ (23 : ℤ) ≡ 7 [ZMOD 8] ∧
      (2031 : ℤ) ≡ 7 [ZMOD 8]) := by
  refine ⟨sq_mod_eight, ?_, by decide⟩
  rintro n hn ⟨x, y, z, rfl⟩
  have hx := sq_mod_eight x
  have hy := sq_mod_eight y
  have hz := sq_mod_eight z
  unfold Int.ModEq at hn hx hy hz
  omega

end Arche.Developments.RemaindersKeep.Claim8
