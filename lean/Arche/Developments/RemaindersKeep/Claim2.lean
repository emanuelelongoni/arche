import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the section "Equations without a solution".
-/

/-- A square is 0 or 1 modulo 4. -/
theorem sq_mod_four (x : ℤ) : x ^ 2 ≡ 0 [ZMOD 4] ∨ x ^ 2 ≡ 1 [ZMOD 4] := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [Int.ModEq, pow_two, Int.mul_emod, h]

/-- If 3 divides a sum of two squares, it divides both numbers. -/
theorem three_dvd (x y : ℤ) (h : 3 ∣ x ^ 2 + y ^ 2) : 3 ∣ x ∧ 3 ∣ y := by
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rw [Int.dvd_iff_emod_eq_zero] at h
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hx, hy] at h
  omega

/-- If a sum of two squares is a multiple of 3, it is a multiple of 9. -/
theorem nine_dvd (x y : ℤ) (h : 3 ∣ x ^ 2 + y ^ 2) : 9 ∣ x ^ 2 + y ^ 2 := by
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := three_dvd x y h
  exact ⟨a ^ 2 + b ^ 2, by ring⟩

/-- The claim `m2`. -/
theorem certificate :
    -- a square of an integer is 0 or 1 modulo 4
    (∀ x : ℤ, x ^ 2 ≡ 0 [ZMOD 4] ∨ x ^ 2 ≡ 1 [ZMOD 4]) ∧
    -- no integer congruent to 3 modulo 4 is a sum of two squares
    (∀ n : ℤ, n ≡ 3 [ZMOD 4] → ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = n) ∧
    -- 2027 is congruent to 3
    (2027 : ℤ) ≡ 3 [ZMOD 4] ∧
    -- 21 is congruent to 1 and is not a sum of two squares
    ((21 : ℤ) ≡ 1 [ZMOD 4] ∧ ¬ ∃ x y : ℤ, x ^ 2 + y ^ 2 = 21) ∧
    -- a sum of two squares that is a multiple of 3 is a multiple of 9
    (∀ x y : ℤ, 3 ∣ x ^ 2 + y ^ 2 → 9 ∣ x ^ 2 + y ^ 2) := by
  refine ⟨sq_mod_four, ?_, by decide, ⟨by decide, ?_⟩, nine_dvd⟩
  · rintro n hn ⟨x, y, rfl⟩
    have hx := sq_mod_four x
    have hy := sq_mod_four y
    unfold Int.ModEq at hn hx hy
    omega
  · rintro ⟨x, y, h⟩
    have := nine_dvd x y (by rw [h]; norm_num)
    rw [h] at this
    omega

end Arche.Developments.RemaindersKeep.Claim2
