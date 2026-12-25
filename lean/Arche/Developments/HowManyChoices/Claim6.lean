import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowManyChoices.Claim6

/-!
Certificate for the claim `m6` of `dev.comb.tally.multinomial.how-many-choices`, stated in the problem
"A formula that every beginner believes".
-/

open Finset

/-- A prime `p` divides `binom p k` for `0 < k < p`: it divides `binom p k · k! · (p - k)! = p!`, but
none of the factors of `k!` and `(p - k)!`. -/
theorem dvd_choose {p k : ℕ} (hp : p.Prime) (h0 : 0 < k) (hk : k < p) : p ∣ p.choose k := by
  have h : p ∣ p.choose k * k.factorial * (p - k).factorial := by
    rw [Nat.choose_mul_factorial_mul_factorial hk.le]
    exact hp.dvd_factorial.2 le_rfl
  rcases hp.dvd_mul.1 h with h | h
  · rcases hp.dvd_mul.1 h with h | h
    · exact h
    · exact absurd (hp.dvd_factorial.1 h) (by omega)
  · exact absurd (hp.dvd_factorial.1 h) (by omega)

/-- The claim `m6`. Whole numbers `x`, `y` may be negative; `%` is the remainder, from `0` to `p - 1`. -/
theorem certificate :
    (∀ p : ℕ, p.Prime →
      (∀ k, 0 < k → k < p → p ∣ p.choose k) ∧
      (∀ x y : ℤ, (x + y) ^ p % p = (x ^ p + y ^ p) % p)) ∧
    -- the first part fails for 4
    (Nat.choose 4 2 = 6 ∧ ¬ 4 ∣ 6) ∧
    -- 4 divides a product and none of its factors
    (Nat.choose 4 2 * Nat.factorial 2 * Nat.factorial 2 = 6 * 2 * 2 ∧ 6 * 2 * 2 = 24 ∧
      4 ∣ 6 * 2 * 2 ∧ ¬ 4 ∣ 6 ∧ ¬ 4 ∣ 2) := by
  refine ⟨fun p hp => ⟨fun k => dvd_choose hp, fun x y => ?_⟩, by decide, by decide⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [add_pow, sum_range_succ, sum_range_succ']
  have h : ((q + 1 : ℕ) : ℤ) ∣ ∑ k ∈ range q,
      x ^ (k + 1) * y ^ (q + 1 - (k + 1)) * ((q + 1).choose (k + 1) : ℤ) :=
    dvd_sum fun k hk => Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2
      (dvd_choose hp k.succ_pos (by have := mem_range.1 hk; omega))) _
  obtain ⟨c, hc⟩ := h
  rw [hc, Nat.choose_zero_right, Nat.choose_self, pow_zero, Nat.sub_zero, Nat.sub_self, pow_zero,
    Nat.cast_one, one_mul, mul_one, mul_one, mul_one, add_assoc, Int.mul_add_emod_self_left,
    add_comm (y ^ (q + 1))]

end Arche.Developments.HowManyChoices.Claim6
