import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim7

/-!
Certificate for the claim `m7` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
problem "A lock with two keys".
-/

/-- Modulo one prime `p`: an exponent `1 + (p - 1) t` changes no integer, whether or not `p`
divides it. -/
theorem one_prime {p : ℕ} (hp : p.Prime) (a : ℤ) (t : ℕ) :
    a ^ (1 + (p - 1) * t) ≡ a [ZMOD p] := by
  by_cases h : (p : ℤ) ∣ a
  · have h0 : a ≡ 0 [ZMOD p] := (Int.modEq_zero_iff_dvd).2 h
    have := h0.pow (1 + (p - 1) * t)
    rw [zero_pow (by omega)] at this
    exact this.trans h0.symm
  · have hc : IsCoprime a (p : ℤ) :=
      ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).symm
    have := ((Int.ModEq.pow_card_sub_one_eq_one hp hc).pow t).mul_left a
    rwa [one_pow, mul_one, ← pow_mul, ← pow_succ', add_comm] at this

/-- The claim `m7`. -/
theorem certificate :
    -- different primes `p` and `q`, positive integers `e` and `d` with `e d` congruent to 1
    -- modulo `(p - 1) (q - 1)`: `(a ^ e) ^ d` is `a` modulo `p q` for every integer `a`
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ e d : ℕ, 0 < e → 0 < d →
      e * d ≡ 1 [MOD (p - 1) * (q - 1)] →
      ∀ a : ℤ, (a ^ e) ^ d ≡ a [ZMOD ((p * q : ℕ) : ℤ)]) ∧
    -- the numbers of the example satisfy the hypotheses, and `6 ^ 3` is 18 and `18 ^ 7` is 6
    -- modulo 33
    (33 = 3 * 11 ∧ Nat.Prime 3 ∧ Nat.Prime 11 ∧ 3 * 7 ≡ 1 [MOD (3 - 1) * (11 - 1)] ∧
      6 ^ 3 % 33 = 18 ∧ 18 ^ 7 % 33 = 6) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
  intro p q hp hq hpq e d he hd hed a
  have hpos : 1 ≤ e * d := Nat.mul_pos he hd
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hpos).1 hed.symm
  have h1 : e * d = 1 + (p - 1) * ((q - 1) * s) := by rw [← mul_assoc, ← hs]; omega
  have h2 : e * d = 1 + (q - 1) * ((p - 1) * s) := by
    rw [h1, ← mul_assoc, ← mul_assoc, mul_comm (p - 1)]
  have hp' := one_prime hp a ((q - 1) * s)
  have hq' := one_prime hq a ((p - 1) * s)
  rw [← h1] at hp'
  rw [← h2] at hq'
  rw [← pow_mul]
  push_cast
  have hc : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hpq)
  exact (Int.modEq_iff_dvd).2 (hc.mul_dvd hp'.dvd hq'.dvd)

end Arche.Developments.PowersReturn.Claim7
