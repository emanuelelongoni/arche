import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace Arche.Developments.WhoPays.Claim4

/-!
Certificate for the claim `m4` of `dev.nt.places.approximation.who-pays`, stated in the pause of the
section "A world for each size".

`ℚ_[5]` is the field of the 5-adic numbers. `HasSum u s` says that the series with the terms `u n`
converges to `s`.
-/

/-- 5 is a prime number. -/
local instance fact_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The digits of `...1313132`, from the right: first 2, then 3 and 1 in turn. -/
def digit (n : ℕ) : ℕ := if n = 0 then 2 else if n % 2 = 1 then 3 else 1

/-- The series `1 + 25 + 25 ^ 2 + ...` converges to `-1/24` in the 5-adic numbers. -/
theorem hasSum_pow : HasSum (fun k : ℕ => (25 : ℚ_[5]) ^ k) (-1 / 24) := by
  have h5 : ‖(5 : ℚ_[5])‖ < 1 := by simpa using Padic.norm_p_lt_one (p := 5)
  have h : ‖(25 : ℚ_[5])‖ < 1 := by
    rw [show (25 : ℚ_[5]) = 5 * 5 by norm_num, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h5.le).trans_lt h5
  have := hasSum_geometric_of_norm_lt_one h
  norm_num at this ⊢
  exact this

/-- The claim `m4`. -/
theorem certificate :
    -- the last digits are 2, 3, 1, 3, 1, 3, 1, and they repeat with the period 2 after the first
    (List.range 7).map digit = [2, 3, 1, 3, 1, 3, 1] ∧
    (∀ n, 1 ≤ n → digit (n + 2) = digit n) ∧
    -- the number with these digits in base 5 is 1/3
    HasSum (fun n : ℕ => (digit n : ℚ_[5]) * 5 ^ n) (1 / 3) ∧
    -- `8 + 8 * 25 + 8 * 25 ^ 2 + ...` is `-1/3`, and `2 + 5 * (-1/3)` is `1/3`
    HasSum (fun k : ℕ => 8 * (25 : ℚ_[5]) ^ k) (-1 / 3) ∧
    (2 : ℚ_[5]) + 5 * ∑' k : ℕ, 8 * (25 : ℚ_[5]) ^ k = 1 / 3 := by
  have h8 : HasSum (fun k : ℕ => 8 * (25 : ℚ_[5]) ^ k) (-1 / 3) := by
    have := hasSum_pow.mul_left 8
    norm_num at this ⊢
    exact this
  refine ⟨by decide, fun n hn => ?_, ?_, h8, ?_⟩
  · have h0 : n ≠ 0 := by omega
    simp [digit, h0]
  · have hpow (k : ℕ) : (5 : ℚ_[5]) ^ (2 * k) = 25 ^ k := by
      rw [pow_mul]
      norm_num
    have even : HasSum (fun k : ℕ => (digit (2 * k) : ℚ_[5]) * 5 ^ (2 * k)) (1 + -1 / 24) := by
      refine ((hasSum_ite_eq (0 : ℕ) (1 : ℚ_[5])).add hasSum_pow).congr_fun fun k => ?_
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num [digit]
      · simp [digit, hk, hpow]
    have odd : HasSum (fun k : ℕ => (digit (2 * k + 1) : ℚ_[5]) * 5 ^ (2 * k + 1))
        (15 * (-1 / 24)) := by
      refine (hasSum_pow.mul_left 15).congr_fun fun k => ?_
      have : digit (2 * k + 1) = 3 := by
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        simp [digit, h1]
      rw [this, pow_succ, hpow]
      push_cast
      ring
    have h := HasSum.even_add_odd (f := fun n : ℕ => (digit n : ℚ_[5]) * 5 ^ n) even odd
    norm_num at h ⊢
    exact h
  · rw [h8.tsum_eq]
    norm_num

end Arche.Developments.WhoPays.Claim4
