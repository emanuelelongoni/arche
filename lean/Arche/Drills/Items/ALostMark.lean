import Arche.Lessons.Next.N1Cancel.WrongFormula
import Mathlib.Data.Nat.Choose.Dvd

set_option autoImplicit false

namespace Arche.Drills.Items.ALostMark

/-!
Certificates for the drills of
`library/drills/dev.ring.cancel.power-additive.a-lost-mark.yaml`.

The clock with `m` hours is `ZMod m`. `Additive m n` says that `(a + b)^n = a^n + b^n` for all
elements of all commutative rings of characteristic `m`, and `CharP R m` that the ring `R` has
characteristic `m`; `characteristic` shows that for `m ≥ 1` this is the definition in the drills.
-/

open Polynomial Finset Arche.Lessons.Next.N1Cancel.WrongFormula

universe w

/-- For `m ≥ 1`, a ring has characteristic `m` if and only if `m` is the least number of ones,
at least one of them, whose sum is `0`. -/
theorem characteristic (R : Type*) [Ring R] (m : ℕ) (hm : 1 ≤ m) :
    CharP R m ↔ IsLeast {k : ℕ | 1 ≤ k ∧ (k : R) = 0} m := by
  constructor
  · intro h
    exact ⟨⟨hm, CharP.cast_eq_zero R m⟩, fun k hk =>
      Nat.le_of_dvd hk.1 ((CharP.cast_eq_zero_iff R m k).mp hk.2)⟩
  · rintro ⟨⟨-, h0⟩, hl⟩
    refine ⟨fun k => ⟨fun hk => ?_, ?_⟩⟩
    · by_contra hd
      have hr : ((k % m : ℕ) : R) = 0 := by
        have := congrArg (Nat.cast (R := R)) (Nat.div_add_mod k m)
        rwa [Nat.cast_add, Nat.cast_mul, h0, zero_mul, zero_add, hk] at this
      have h1 : 1 ≤ k % m := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
      exact absurd (hl ⟨h1, hr⟩) (not_le.mpr (Nat.mod_lt k hm))
    · rintro ⟨c, rfl⟩
      rw [Nat.cast_mul, h0, zero_mul]

/-- `cubes-on-clocks`: among the clocks with `2, 3, 4, 5, 6, 9` hours the formula for cubes holds
for all hours exactly on those with `2`, `3` and `6` hours. For any number `m` of hours it holds
exactly if `m` divides `6`: for `a = b = 1` it says `8 = 2`, so `6 = 0`, and for whole numbers the
difference of both sides is `3ab(a + b)`, a multiple of `6`, as one of `a`, `b`, `a + b` is
even. -/
theorem cubes_on_clocks :
    (∀ m ∈ ({2, 3, 4, 5, 6, 9} : Finset ℕ),
      (∀ a b : ZMod m, (a + b) ^ 3 = a ^ 3 + b ^ 3) ↔ m ∈ ({2, 3, 6} : Finset ℕ)) ∧
    (∀ m : ℕ, (∀ a b : ZMod m, (a + b) ^ 3 = a ^ 3 + b ^ 3) ↔ m ∣ 6) ∧
    (∀ m : ℕ, (1 + 1 : ZMod m) ^ 3 = 1 ^ 3 + 1 ^ 3 ↔ (6 : ZMod m) = 0) ∧
    (∀ a b : ℤ, (a + b) ^ 3 - (a ^ 3 + b ^ 3) = 3 * a * b * (a + b) ∧
      (Even a ∨ Even b ∨ Even (a + b)) ∧ 6 ∣ (a + b) ^ 3 - (a ^ 3 + b ^ 3)) := by
  have ints (a b : ℤ) : (a + b) ^ 3 - (a ^ 3 + b ^ 3) = 3 * a * b * (a + b) ∧
      (Even a ∨ Even b ∨ Even (a + b)) ∧ 6 ∣ (a + b) ^ 3 - (a ^ 3 + b ^ 3) := by
    have e : (a + b) ^ 3 - (a ^ 3 + b ^ 3) = 3 * a * b * (a + b) := by ring
    have p : Even a ∨ Even b ∨ Even (a + b) := by
      rw [Int.even_add]
      tauto
    refine ⟨e, p, ?_⟩
    rw [e]
    rcases p with ⟨c, h⟩ | ⟨c, h⟩ | ⟨c, h⟩
    · exact ⟨c * b * (a + b), by rw [h]; ring⟩
    · exact ⟨a * c * (a + b), by rw [h]; ring⟩
    · exact ⟨a * b * c, by rw [h]; ring⟩
  have ones (m : ℕ) : (1 + 1 : ZMod m) ^ 3 = 1 ^ 3 + 1 ^ 3 ↔ (6 : ZMod m) = 0 := by
    rw [← sub_eq_zero]
    norm_num
  have six (m : ℕ) : (6 : ZMod m) = 0 ↔ m ∣ 6 := by
    exact_mod_cast ZMod.natCast_eq_zero_iff 6 m
  have all (m : ℕ) : (∀ a b : ZMod m, (a + b) ^ 3 = a ^ 3 + b ^ 3) ↔ m ∣ 6 := by
    refine ⟨fun h => (six m).mp ((ones m).mp (h 1 1)), fun h a b => ?_⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
    obtain ⟨c, hc⟩ := (ints x y).2.2
    have := congrArg (Int.cast (R := ZMod m)) hc
    push_cast at this
    rwa [(six m).mpr h, zero_mul, sub_eq_zero] at this
  refine ⟨fun m hm => ?_, all, ones, ints⟩
  rw [all]
  revert m
  decide

/-- `middle-remainders`: the remainders are `0, 3, 2, 3`, and the binomial coefficients are
`35, 15, 70, 84`. The number `n choose k` is the coefficient of `X^k` in `(1 + X)^n`. A prime `p`
divides `p choose k` for `0 < k < p`; the numbers `6`, `8` and `9` are not primes and do not divide
the given numbers in the middle of their rows. -/
theorem middle_remainders :
    (Nat.choose 7 3 % 7 = 0 ∧ Nat.choose 6 2 % 6 = 3 ∧ Nat.choose 8 4 % 4 = 2 ∧
      Nat.choose 9 3 % 9 = 3) ∧
    (Nat.choose 7 3 = 35 ∧ Nat.choose 6 2 = 15 ∧ Nat.choose 8 4 = 70 ∧ Nat.choose 9 3 = 84) ∧
    (∀ n k : ℕ, ((1 + X : ℤ[X]) ^ n).coeff k = n.choose k) ∧
    (∀ p k : ℕ, p.Prime → 0 < k → k < p → p ∣ p.choose k) ∧
    (¬ Nat.Prime 6 ∧ ¬ Nat.Prime 8 ∧ ¬ Nat.Prime 9) ∧
    (¬ 6 ∣ Nat.choose 6 2 ∧ ¬ 8 ∣ Nat.choose 8 4 ∧ ¬ 9 ∣ Nat.choose 9 3) :=
  ⟨by decide, by decide, fun n k => coeff_one_add_X_pow ℤ n k,
    fun _ _ hp h0 hk => hp.dvd_choose_self h0.ne' hk, by norm_num, by decide⟩

/-- `characteristic-five`: in all commutative rings of characteristic `5` the formulas for `a + b`
with the exponents `5` and `25` and for `a - b` with `5` hold, and those with `10` and `4` do not.
The fourth fails for `X` and `1` in the polynomials over the clock with five hours, where
`(a + b)^10 = a^10 + 2a^5b^5 + b^10` has a middle term that is not `0`; the last fails there and on
the clock for `a = b = 1`, since `2^4 = 16` is `1` and not `2`. -/
theorem characteristic_five :
    (Additive.{w} 5 5 ∧
      (∀ (R : Type w) [CommRing R] [CharP R 5] (a b : R), (a - b) ^ 5 = a ^ 5 - b ^ 5) ∧
      Additive.{w} 5 25 ∧ ¬ Additive.{w} 5 10 ∧ ¬ Additive.{w} 5 4) ∧
    (∀ (R : Type w) [CommRing R] [CharP R 5] (a b : R),
      (a + b) ^ 10 = (a ^ 5 + b ^ 5) ^ 2 ∧
      (a ^ 5 + b ^ 5) ^ 2 = a ^ 10 + 2 * a ^ 5 * b ^ 5 + b ^ 10) ∧
    ((2 * X ^ 5 * 1 ^ 5 : (ZMod 5)[X]) ≠ 0 ∧
      (X + 1 : (ZMod 5)[X]) ^ 10 ≠ X ^ 10 + 1 ^ 10) ∧
    ((2 : ZMod 5) ^ 4 = 16 ∧ (16 : ZMod 5) = 1 ∧ (1 : ZMod 5) ≠ 2 ∧
      (1 + 1 : ZMod 5) ^ 4 ≠ 1 ^ 4 + 1 ^ 4) := by
  have p5 : Nat.Prime 5 := by norm_num
  have h5 : Additive.{w} 5 5 := by simpa using step1.{w} 5 1 p5
  have no (n : ℕ) (h2 : 2 ≤ n) (h : ∀ k, n ≠ 5 ^ k) : ¬ Additive.{w} 5 n := fun H => by
    obtain ⟨-, k, -, hk⟩ := step4 5 n (by norm_num) h2 H
    exact h k hk
  have ten (k : ℕ) : 10 ≠ 5 ^ k := fun h => by
    have : 2 ∣ 5 ^ k := h ▸ (by norm_num : 2 ∣ 10)
    exact absurd (Nat.prime_two.dvd_of_dvd_pow this) (by norm_num)
  have four (k : ℕ) : 4 ≠ 5 ^ k := fun h => by
    have : 2 ∣ 5 ^ k := h ▸ (by norm_num : 2 ∣ 4)
    exact absurd (Nat.prime_two.dvd_of_dvd_pow this) (by norm_num)
  refine ⟨⟨h5, fun R _ _ a b => ?_, step1.{w} 5 2 p5, no 10 (by norm_num) ten,
    no 4 (by norm_num) four⟩, fun R _ _ a b => ⟨?_, by ring⟩, ⟨fun h => ?_, fun h => ?_⟩,
    by decide⟩
  · rw [sub_eq_add_neg, h5 R a (-b)]
    ring
  · rw [← h5 R a b]
    ring
  · have := congrArg (fun f : (ZMod 5)[X] => f.coeff 5) h
    rw [one_pow, mul_one, show (2 : (ZMod 5)[X]) = C 2 from rfl] at this
    simp only [coeff_C_mul, coeff_X_pow, coeff_zero] at this
    exact absurd this (by decide)
  · have := compare 5 10 (by rwa [one_pow] at h) 5 (by norm_num) (by norm_num)
    exact absurd this (by decide)

/-- The number of odd numbers in the `n`-th row of Pascal's triangle. -/
def oddInRow (n : ℕ) : ℕ := ((range (n + 1)).filter fun k => Odd (n.choose k)).card

/-- `odd-numbers-in-rows`: the rows `16`, `10` and `7` contain `2`, `4` and `8` odd numbers. The
`n`-th row consists of the coefficients of `(1 + X)^n`. With the coefficients `0` and `1`, where
`1 + 1 = 0`, such a coefficient is not `0` exactly if the number is odd, and the products of the
explanation are right. The last part is its general remark: if `n` is the sum of the different
powers `2^i` with `i` in `S`, then `(1 + X)^n` is the product of the `1 + X^(2^i)`. -/
theorem odd_numbers_in_rows :
    (oddInRow 16 = 2 ∧ oddInRow 10 = 4 ∧ oddInRow 7 = 8) ∧
    (∀ n k : ℕ, ((1 + X : ℤ[X]) ^ n).coeff k = n.choose k ∧
      (((1 + X : (ZMod 2)[X]) ^ n).coeff k ≠ 0 ↔ Odd (n.choose k))) ∧
    ((1 + X : (ZMod 2)[X]) ^ 16 = 1 + X ^ 16 ∧
      (1 + X : (ZMod 2)[X]) ^ 10 = (1 + X) ^ 8 * (1 + X) ^ 2 ∧
      (1 + X : (ZMod 2)[X]) ^ 8 * (1 + X) ^ 2 = (1 + X ^ 8) * (1 + X ^ 2) ∧
      (1 + X ^ 8 : (ZMod 2)[X]) * (1 + X ^ 2) = 1 + X ^ 2 + X ^ 8 + X ^ 10 ∧
      (1 + X : (ZMod 2)[X]) ^ 7 = (1 + X ^ 4) * (1 + X ^ 2) * (1 + X) ∧
      (1 + X ^ 4 : (ZMod 2)[X]) * (1 + X ^ 2) * (1 + X) =
        1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) ∧
    (∀ S : Finset ℕ, (1 + X : (ZMod 2)[X]) ^ (∑ i ∈ S, 2 ^ i) = ∏ i ∈ S, (1 + X ^ 2 ^ i)) := by
  have pw (k : ℕ) : (1 + X : (ZMod 2)[X]) ^ 2 ^ k = 1 + X ^ 2 ^ k := by
    rw [step1 2 k Nat.prime_two (ZMod 2)[X] 1 X, one_pow]
  have p1 : (1 + X : (ZMod 2)[X]) ^ 2 = 1 + X ^ 2 := pw 1
  have p2 : (1 + X : (ZMod 2)[X]) ^ 4 = 1 + X ^ 4 := pw 2
  have p3 : (1 + X : (ZMod 2)[X]) ^ 8 = 1 + X ^ 8 := pw 3
  refine ⟨by decide +kernel, fun n k => ⟨coeff_one_add_X_pow ℤ n k, ?_⟩,
    ⟨pw 4, by ring, by rw [p1, p3], by ring, by rw [← p1, ← p2]; ring, by ring⟩, fun S => ?_⟩
  · rw [coeff_one_add_X_pow, ZMod.natCast_ne_zero_iff_odd]
  · rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => pw i

/-- `law-or-accident`: of the six pairs exactly `(7, 49)` and `(2, 8)` give a law. In general, for
`m, n ≥ 2` it is a law exactly if `m` is a prime and `n` a power of it. On the clock with `6` hours
every hour is its own cube and the formula holds for `n = 3`, but it fails for `X` and `1` in the
polynomials over this clock. On the clock with `5` hours `a^5 = a` and `a^9 = a`, so the formula
holds for `n = 9`. In every ring of characteristic `4` it fails for `n = 4` and `a = b = 1`. -/
theorem law_or_accident :
    (¬ Additive.{w} 4 4 ∧ Additive.{w} 7 49 ∧ ¬ Additive.{w} 6 3 ∧ Additive.{w} 2 8 ∧
      ¬ Additive.{w} 5 9 ∧ ¬ Additive.{w} 9 27) ∧
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      (Additive.{w} m n ↔ m.Prime ∧ ∃ k, 1 ≤ k ∧ n = m ^ k)) ∧
    ((∀ a : ZMod 6, a ^ 3 = a) ∧ (∀ a b : ZMod 6, (a + b) ^ 3 = a ^ 3 + b ^ 3) ∧
      (X + 1 : (ZMod 6)[X]) ^ 3 ≠ X ^ 3 + 1 ^ 3) ∧
    ((∀ a : ZMod 5, a ^ 5 = a ∧ a ^ 9 = a) ∧
      ∀ a b : ZMod 5, (a + b) ^ 9 = a ^ 9 + b ^ 9) ∧
    (∀ (R : Type*) [CommRing R] [CharP R 4], (1 + 1 : R) ^ 4 ≠ 1 ^ 4 + 1 ^ 4) := by
  have law (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
      Additive.{w} m n ↔ m.Prime ∧ ∃ k, 1 ≤ k ∧ n = m ^ k := (power_additive.{w} n hn).1 m hm
  have comp (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (h : ¬ m.Prime) : ¬ Additive.{w} m n :=
    fun H => h ((law m n hm hn).mp H).1
  have nine : ∀ a : ZMod 5, a ^ 5 = a ∧ a ^ 9 = a := by decide
  refine ⟨⟨comp 4 4 (by norm_num) (by norm_num) (by norm_num), step1.{w} 7 2 (by norm_num),
    comp 6 3 (by norm_num) (by norm_num) (by norm_num), step1.{w} 2 3 (by norm_num), fun H => ?_,
    comp 9 27 (by norm_num) (by norm_num) (by norm_num)⟩, law,
    ⟨one_ring.2.2.1, fun a b => (one_ring.2.2.2.1 a b).2, one_ring.2.2.2.2.2.1.2.2⟩,
    ⟨nine, fun a b => by rw [(nine _).2, (nine _).2, (nine _).2]⟩, fun R _ _ h => ?_⟩
  · obtain ⟨-, k, hk, h⟩ := (law 5 9 (by norm_num) (by norm_num)).mp H
    have : 5 ∣ 9 := h ▸ dvd_pow_self 5 (by omega)
    exact absurd this (by norm_num)
  · have h4 : ((14 : ℕ) : R) = 0 := by
      push_cast
      linear_combination h
    exact absurd ((CharP.cast_eq_zero_iff R 4 14).mp h4) (by norm_num)

end Arche.Drills.Items.ALostMark
