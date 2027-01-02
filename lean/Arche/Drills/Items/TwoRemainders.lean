import Arche.Drills.Claims.TwoRemainders

/-!
Certificates for the fixed drills of `ring.crt.preimage`. The remainder of an integer `x` on division
by `m` is `x % m`, and `x ≡ y [ZMOD m]` says that `x` and `y` have the same remainder.
-/

set_option autoImplicit false

open Polynomial

namespace Arche.Drills.Items.TwoRemainders

/-- Drill `ring.crt.preimage/which-pairs`. Options 0, 2 and 3 have the solutions `9`, `54` and `14`,
options 1 and 4 have none, since one condition says odd and the other even. In general, a common
divisor of both moduli forces the prescribed remainders to agree modulo it, and there is a solution
exactly when they agree modulo the greatest common divisor. -/
theorem which_pairs :
    (((9 : ℤ) % 4 = 1 ∧ (9 : ℤ) % 6 = 3) ∧ ((54 : ℤ) % 7 = 5 ∧ (54 : ℤ) % 9 = 0) ∧
      ((14 : ℤ) % 6 = 2 ∧ (14 : ℤ) % 9 = 5)) ∧
    (¬ (∃ x : ℤ, x % 4 = 1 ∧ x % 6 = 2) ∧ ¬ ∃ x : ℤ, x % 8 = 3 ∧ x % 12 = 6) ∧
    (∀ x : ℤ, (x % 4 = 1 → Odd x) ∧ (x % 6 = 2 → Even x) ∧ (x % 8 = 3 → Odd x) ∧
      (x % 12 = 6 → Even x)) ∧
    (∀ m n r s d : ℤ, d ∣ m → d ∣ n → (∃ x : ℤ, x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]) →
      r ≡ s [ZMOD d]) ∧
    ∀ m n r s : ℤ, (∃ x : ℤ, x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]) ↔ r ≡ s [ZMOD (Int.gcd m n)] := by
  have clash : ∀ m n r s d : ℤ, d ∣ m → d ∣ n → (∃ x : ℤ, x ≡ r [ZMOD m] ∧ x ≡ s [ZMOD n]) →
      r ≡ s [ZMOD d] := fun m n r s d h1 h2 ⟨x, k1, k2⟩ =>
    (k1.of_dvd h1).symm.trans (k2.of_dvd h2)
  refine ⟨by decide, ⟨?_, ?_⟩, ?_, clash, fun m n r s =>
    ⟨clash m n r s _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..), fun h => ?_⟩⟩
  · rintro ⟨x, h⟩
    omega
  · rintro ⟨x, h⟩
    omega
  · intro x
    rw [Int.odd_iff, Int.even_iff]
    omega
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
    have e := Int.gcd_eq_gcd_ab m n
    refine ⟨r + m * (Int.gcdA m n * k), Int.modEq_iff_dvd.2 ⟨-(Int.gcdA m n * k), by ring⟩,
      Int.modEq_iff_dvd.2 ⟨Int.gcdB m n * k, ?_⟩⟩
    linear_combination hk + k * e

/-- Drill `ring.crt.preimage/find-the-handles`. Among `0, …, 27` exactly `21`, `8` and `19` have the
three pairs of remainders; the multiples of `7` and of `4` are looked through as in the explanation. -/
theorem find_the_handles :
    (∀ x < 28, (x % 4 = 1 ∧ x % 7 = 0) ↔ x = 21) ∧
    (∀ x < 28, (x % 4 = 0 ∧ x % 7 = 1) ↔ x = 8) ∧
    (∀ x < 28, (x % 4 = 3 ∧ x % 7 = 5) ↔ x = 19) ∧
    (∀ x < 28, 7 ∣ x ↔ x = 0 ∨ x = 7 ∨ x = 14 ∨ x = 21) ∧
    (3 * 21 + 5 * 8 = 103 ∧ 103 - 3 * 28 = 19) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_, by decide⟩ <;> omega

/-- Drill `ring.crt.preimage/integer-polynomial`. No polynomial with integer coefficients has the
values `1` at `1` and `0` at `-1`. The powers of `1` and `-1` are odd, and `f(1)` and `f(-1)` are even
exactly when the sum of the coefficients is. The rational polynomial `(1 + X)/2` has these values. -/
theorem integer_polynomial :
    (¬ ∃ f : ℤ[X], f.eval 1 = 1 ∧ f.eval (-1) = 0) ∧
    (∀ k : ℕ, Odd ((1 : ℤ) ^ k) ∧ Odd ((-1 : ℤ) ^ k)) ∧
    (∀ f : ℤ[X], (Even (f.eval 1) ↔ Even (f.sum fun _ c => c)) ∧
      (Even (f.eval (-1)) ↔ Even (f.sum fun _ c => c))) ∧
    ((C (1 / 2) * (1 + X) : ℚ[X]).eval 1 = 1 ∧ (C (1 / 2) * (1 + X) : ℚ[X]).eval (-1) = 0) := by
  have one : ∀ f : ℤ[X], f.eval 1 = f.sum fun _ c => c := fun f => by
    simp [eval_eq_sum]
  have parity : ∀ f : ℤ[X], Even (f.eval 1) ↔ Even (f.eval (-1)) := fun f => by
    have h : (2 : ℤ) ∣ f.eval 1 - f.eval (-1) :=
      (show (2 : ℤ) = 1 - -1 by norm_num) ▸ sub_dvd_eval_sub 1 (-1) f
    rw [Int.even_iff, Int.even_iff]
    omega
  refine ⟨?_, fun k => ⟨Odd.pow (by decide), Odd.pow (by decide)⟩,
    fun f => ⟨by rw [one], by rw [← parity, one]⟩, by norm_num⟩
  rintro ⟨f, h1, h2⟩
  have := parity f
  rw [h1, h2] at this
  exact absurd (this.2 (by decide)) (by decide)

/-- Drill `ring.crt.preimage/large-power`. The three remainders of `2 ^ 99`, and the steps of the
explanation. -/
theorem large_power :
    (2 ^ 99 % 3 = 2 ∧ 2 ^ 99 % 5 = 3 ∧ 2 ^ 99 % 15 = 8) ∧
    ((2 : ZMod 3) = -1 ∧ Odd 99) ∧
    (2 ^ 4 = 16 ∧ 16 % 5 = 1 ∧ 99 = 4 * 24 + 3 ∧ 2 ^ 99 % 5 = 2 ^ 3 % 5) ∧
    (10 * 2 + 6 * 3 = 38 ∧ 38 - 30 = 8) := by
  refine ⟨by norm_num, ⟨by decide, by decide⟩, by norm_num, by norm_num⟩

/-- Drill `ring.crt.preimage/count-roots`. The numbers of solutions of `x² = x` modulo `15`, `30` and
`9`. Modulo a prime only `0` and `1` are solutions; for coprime moduli the numbers of solutions
multiply; `9` is not a product of two smaller coprime numbers; and `3` divides at most one of `x` and
`x - 1`, so that `9` divides `x (x - 1)` only if it divides one of them. -/
theorem count_roots :
    (((Finset.range 15).filter fun x => x ^ 2 % 15 = x % 15).card = 4 ∧
      ((Finset.range 30).filter fun x => x ^ 2 % 30 = x % 30).card = 8 ∧
      ((Finset.range 9).filter fun x => x ^ 2 % 9 = x % 9).card = 2) ∧
    (∀ p : ℕ, p.Prime → ∀ x : ZMod p, x * (x - 1) = 0 ↔ x = 0 ∨ x = 1) ∧
    (∀ m n : ℕ, m.Coprime n → Nat.card {x : ZMod (m * n) // x ^ 2 = x} =
      Nat.card {x : ZMod m // x ^ 2 = x} * Nat.card {x : ZMod n // x ^ 2 = x}) ∧
    (¬ ∃ m < 9, ∃ n < 9, m.Coprime n ∧ m * n = 9) ∧
    (∀ x : ℤ, ¬ (3 ∣ x ∧ 3 ∣ x - 1) ∧ (9 ∣ x * (x - 1) → 9 ∣ x ∨ 9 ∣ x - 1)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, fun p hp x => ?_, fun m n h => ?_, by decide,
    fun x => ⟨by omega, fun h => ?_⟩⟩
  · have := Fact.mk hp
    rw [mul_eq_zero, sub_eq_zero]
  · rw [← Nat.card_prod]
    refine Nat.card_congr (((ZMod.chineseRemainder h).toEquiv.subtypeEquiv fun x => ?_).trans
      (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => x ^ 2 = x)
        (q := fun x : ZMod n => x ^ 2 = x)))
    rw [← (ZMod.chineseRemainder h).injective.eq_iff, map_pow, Prod.ext_iff]
    rfl
  · by_cases h3 : (3 : ℤ) ∣ x
    · have : IsCoprime (9 : ℤ) (x - 1) := by
        obtain ⟨k, rfl⟩ := h3
        exact ⟨k ^ 2, -(3 * k + 1), by ring⟩
      exact Or.inl (this.dvd_of_dvd_mul_right h)
    · right
      have h3' : IsCoprime (3 : ℤ) x := (Int.prime_three.coprime_iff_not_dvd).2 h3
      have : IsCoprime (9 : ℤ) x := by simpa using h3'.pow_left (m := 2)
      exact this.dvd_of_dvd_mul_left h

/-- Drill `ring.crt.preimage/sixty`. Line 0 follows from the assumption and line 2 from line 1. Line 1
does not follow from line 0: `30` is divisible by `6` and `10` and not by `60`, and `0` and `30` refute
the claim. What follows is divisibility by the least common multiple `30`. For positive numbers the
least common multiple is the product exactly when they are coprime. -/
theorem sixty :
    (∀ x y : ℤ, x % 6 = y % 6 → x % 10 = y % 10 → 6 ∣ x - y ∧ 10 ∣ x - y) ∧
    (¬ ∀ x y : ℤ, 6 ∣ x - y ∧ 10 ∣ x - y → 60 ∣ x - y) ∧
    (∀ x y : ℤ, 60 ∣ x - y → x % 60 = y % 60) ∧
    ((6 : ℤ) ∣ 30 ∧ (10 : ℤ) ∣ 30 ∧ ¬ (60 : ℤ) ∣ 30) ∧
    ((0 : ℤ) % 6 = 30 % 6 ∧ (0 : ℤ) % 10 = 30 % 10 ∧ (0 : ℤ) % 60 ≠ 30 % 60) ∧
    (Nat.lcm 6 10 = 30 ∧ ∀ x y : ℤ, 6 ∣ x - y ∧ 10 ∣ x - y → 30 ∣ x - y) ∧
    ∀ m n : ℕ, 0 < m → 0 < n → (Nat.lcm m n = m * n ↔ m.Coprime n) := by
  refine ⟨fun x y => by omega, fun h => ?_, fun x y => by omega, by decide, by decide,
    ⟨by decide, fun x y => by omega⟩, fun m n hm hn => ⟨fun h => ?_, fun h => h.lcm_eq_mul⟩⟩
  · have := h 30 0 (by decide)
    omega
  · have e := Nat.gcd_mul_lcm m n
    rw [h] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hm hn) (e.trans (one_mul _).symm)

/-- Drill `ring.crt.preimage/three-moduli`. The numbers `1` and `13` solve options 0 and 1; options 2
and 3 have no solution, and the last lines give the clashes modulo `2` and modulo `3`. -/
theorem three_moduli :
    ((1 : ℤ) % 6 = 1 ∧ (1 : ℤ) % 10 = 1 ∧ (1 : ℤ) % 15 = 1) ∧
    ((13 : ℤ) % 6 = 1 ∧ (13 : ℤ) % 10 = 3 ∧ (13 : ℤ) % 15 = 13) ∧
    (¬ ∃ x : ℤ, x % 6 = 1 ∧ x % 10 = 2 ∧ x % 15 = 7) ∧
    (¬ ∃ x : ℤ, x % 6 = 0 ∧ x % 10 = 0 ∧ x % 15 = 5) ∧
    (∀ x : ℤ, (x % 6 = 1 → x % 2 = 1) ∧ (x % 10 = 2 → x % 2 = 0)) ∧
    (∀ x : ℤ, (x % 6 = 0 → x % 3 = 0) ∧ (x % 15 = 5 → x % 3 = 2)) := by
  refine ⟨by decide, by decide, ?_, ?_, fun x => by omega, fun x => by omega⟩ <;>
  · rintro ⟨x, h⟩
    omega

/-- Drill `ring.crt.preimage/one-for-each-prime`. No integer is `0` modulo `2` and `1` modulo every
other prime: an integer that infinitely many primes divide is `0`, so `x` would be `1`, which is odd.
Any finite number of the conditions have a common solution. -/
theorem one_for_each_prime :
    (¬ ∃ x : ℤ, ∀ p : Nat.Primes, x ≡ (if p.1 = 2 then 0 else 1) [ZMOD p.1]) ∧
    (∀ z : ℤ, {p : ℕ | p.Prime ∧ (p : ℤ) ∣ z}.Infinite → z = 0) ∧
    (∀ x : ℤ, (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ x - 1) → x = 1) ∧
    ∀ S : Finset Nat.Primes, ∃ x : ℤ, ∀ p ∈ S, x ≡ (if p.1 = 2 then 0 else 1) [ZMOD p.1] := by
  have zero : ∀ z : ℤ, {p : ℕ | p.Prime ∧ (p : ℤ) ∣ z}.Infinite → z = 0 := by
    intro z h
    by_contra hz
    refine h ((Set.finite_Iic z.natAbs).subset fun p hp => ?_)
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hz) (Int.natCast_dvd.1 hp.2)
  have one : ∀ x : ℤ, (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ x - 1) → x = 1 := by
    intro x h
    refine sub_eq_zero.1 (zero _ ?_)
    refine (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono fun p hp => ?_
    exact ⟨hp.1, h p hp.1 hp.2⟩
  refine ⟨?_, zero, one, fun S =>
    Claims.TwoRemainders.finitely_many (fun p : Nat.Primes => (p.1 : ℤ)) _ S
      fun p _ q _ h => Claims.TwoRemainders.primes_coprime p q h⟩
  rintro ⟨x, hx⟩
  have e : x = 1 := one x fun p hp h2 => by
    have := hx ⟨p, hp⟩
    rw [ite_eq_right h2] at this
    exact Int.modEq_iff_dvd.1 this.symm
  have := hx ⟨2, Nat.prime_two⟩
  rw [e, ite_eq_left rfl] at this
  exact absurd this (by decide)

end Arche.Drills.Items.TwoRemainders
