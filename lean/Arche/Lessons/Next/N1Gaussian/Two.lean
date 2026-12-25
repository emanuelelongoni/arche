import Arche.Lessons.Next.N1Gaussian.Power

/-!
# When two is a square, by one power of `1 + i`

Certificate for `nt.reciprocity.two.proof-a-power-of-one-plus-i`.  The calculation runs in the
quotient `R p` of the Gaussian integers.  Mathlib's theorems on the quadratic character of `2` are not
used; Euler's criterion is.
-/

namespace Arche.Lessons.Next.N1Gaussian.Two

open Worlds Power

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- Step 1, on the one hand: `(1 + i)^p = (1 + i) 2^h i^h`. -/
theorem one_hand {n h : ℕ} (e : n = 2 * h + 1) :
    (1 + I : R p) ^ n = (1 + I) * (2 ^ h * I ^ h) := by
  have s : (1 + I : R p) ^ 2 = 2 * I := by linear_combination I_sq (p := p)
  rw [e, pow_succ', pow_mul, s, mul_pow]

/-- Step 1: the factor `1 + i` may be cancelled, because `(1 + i)(1 - i) = 2` is invertible. -/
theorem isUnit_one_add_I (h2 : p ≠ 2) : IsUnit (1 + I : R p) := by
  have u : IsUnit (2 : R p) := by
    have := (IsUnit.mk0 _ (two_ne_zero' h2)).map (ι : ZMod p →+* R p)
    rwa [map_ofNat] at this
  have e : (1 + I : R p) * (1 - I) = 2 := by linear_combination -I_sq (p := p)
  rw [← e] at u
  exact isUnit_of_mul_isUnit_left u

/-- Step 1, on the other hand, for `p ≡ 1` modulo `4`. -/
theorem other_hand_one (h : p % 4 = 1) : (1 + I : R p) ^ p = (1 + I) * 1 := by
  rw [pow_one_mod h, mul_one]

/-- Step 1, on the other hand, for `p ≡ 3` modulo `4`. -/
theorem other_hand_three (h : p % 4 = 3) : (1 + I : R p) ^ p = (1 + I) * -I := by
  have e : (1 + I : R p) = el 1 1 := by simp [el]
  have c : (el 1 (-1) : R p) = 1 - I := by simp [el, sub_eq_add_neg]
  rw [e, pow_three_mod h, c, ← e]
  linear_combination I_sq (p := p)

/-- From `2^h (-1)^k = 1` in the quotient to `2^h = (-1)^k` modulo `p`: two integers are equal in the
quotient only if they are congruent. -/
theorem descend {h k : ℕ} (e : (2 : R p) ^ h * (-1) ^ k = 1) : (2 : ZMod p) ^ h = (-1) ^ k := by
  apply ι_injective
  rw [map_pow, map_pow, map_neg, map_one, map_ofNat]
  have s : ((-1 : R p) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination (-1) ^ k * e - 2 ^ h * s

/-- Step 2. -/
theorem case_one (h : p % 4 = 1) : (2 : ZMod p) ^ ((p - 1) / 2) = (-1) ^ ((p - 1) / 4) := by
  have e := one_hand (p := p) (n := p) (h := (p - 1) / 2) (by omega)
  rw [other_hand_one h] at e
  have c := (isUnit_one_add_I (p := p) (by omega)).mul_left_cancel e
  apply descend
  have i : (I : R p) ^ ((p - 1) / 2) = (-1) ^ ((p - 1) / 4) := by
    rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, I_sq]
  rw [← i, ← c]

/-- Step 3. -/
theorem case_three (h : p % 4 = 3) : (2 : ZMod p) ^ ((p - 1) / 2) = (-1) ^ ((p + 1) / 4) := by
  have e := one_hand (p := p) (n := p) (h := (p - 1) / 2) (by omega)
  rw [other_hand_three h] at e
  have c := (isUnit_one_add_I (p := p) (by omega)).mul_left_cancel e
  apply descend
  have i : (I : R p) ^ ((p - 1) / 2 + 1) = (-1) ^ ((p + 1) / 4) := by
    rw [show (p - 1) / 2 + 1 = 2 * ((p + 1) / 4) by omega, pow_mul, I_sq]
  rw [← i, pow_succ, ← mul_assoc, ← c]
  linear_combination -I_sq (p := p)

/-- Steps 2 and 3, the parity of the exponents. -/
theorem sign :
    ((p % 8 = 1 ∨ p % 8 = 7) → (2 : ZMod p) ^ ((p - 1) / 2) = 1) ∧
    ((p % 8 = 3 ∨ p % 8 = 5) → (2 : ZMod p) ^ ((p - 1) / 2) = -1) := by
  refine ⟨?_, ?_⟩ <;> rintro (h | h)
  · rw [case_one (by omega), Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
  · rw [case_three (by omega), Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
  · rw [case_three (by omega), Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  · rw [case_one (by omega), Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

/-- The two forms of the statement agree: the parity of `(p² - 1)/8`. -/
theorem exponent (n : ℕ) :
    ((n % 8 = 1 ∨ n % 8 = 7) → Even ((n ^ 2 - 1) / 8)) ∧
    ((n % 8 = 3 ∨ n % 8 = 5) → Odd ((n ^ 2 - 1) / 8)) := by
  have d := Nat.div_add_mod n 8
  generalize n / 8 = m at d
  refine ⟨?_, ?_⟩ <;> rintro (h | h) <;> rw [h] at d <;> subst d
  · rw [show (8 * m + 1) ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + m)) by
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring, Nat.mul_div_cancel_left _ (by decide)]
    exact even_two_mul _
  · rw [show (8 * m + 7) ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + 7 * m + 3)) by
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring, Nat.mul_div_cancel_left _ (by decide)]
    exact even_two_mul _
  · rw [show (8 * m + 3) ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + 3 * m) + 1) by
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring, Nat.mul_div_cancel_left _ (by decide)]
    exact odd_two_mul_add_one _
  · rw [show (8 * m + 5) ^ 2 - 1 = 8 * (2 * (4 * m ^ 2 + 5 * m + 1) + 1) by
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring, Nat.mul_div_cancel_left _ (by decide)]
    exact odd_two_mul_add_one _

/-- Step 4, by Euler's criterion. -/
theorem both_forms (h2 : p ≠ 2) :
    (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7) ∧
    legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8) := by
  have odd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left h2
  have : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  have half : p / 2 = (p - 1) / 2 := by omega
  have euler := ZMod.euler_criterion p (two_ne_zero' h2)
  have cases : (p % 8 = 1 ∨ p % 8 = 7) ∨ (p % 8 = 3 ∨ p % 8 = 5) := by omega
  rw [half] at euler
  have cast : (((2 : ℤ) : ZMod p)) ≠ 0 := by exact_mod_cast two_ne_zero' (p := p) h2
  rcases cases with h | h
  · have sq := euler.mpr ((sign (p := p)).1 h)
    refine ⟨iff_of_true sq h, ?_⟩
    rw [((exponent p).1 h).neg_one_pow, legendreSym.eq_one_iff p cast]
    exact_mod_cast sq
  · have nsq : ¬ IsSquare (2 : ZMod p) := by
      rw [euler, (sign (p := p)).2 h]
      exact ZMod.neg_one_ne_one
    refine ⟨iff_of_false nsq (by omega), ?_⟩
    rw [((exponent p).2 h).neg_one_pow, legendreSym.eq_neg_one_iff p]
    exact_mod_cast nsq

/-- `nt.reciprocity.two.proof-a-power-of-one-plus-i`.  Both forms of the statement, that they agree,
and the examples. -/
theorem two :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7) ∧
      legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8)) ∧
    (∀ n : ℕ, ((n % 8 = 1 ∨ n % 8 = 7) → Even ((n ^ 2 - 1) / 8)) ∧
      ((n % 8 = 3 ∨ n % 8 = 5) → Odd ((n ^ 2 - 1) / 8))) ∧
    3 ^ 2 = 7 + 2 ∧ 6 ^ 2 = 2 * 17 + 2 ∧
    (∀ x : ZMod 3, x ≠ 0 ∧ IsSquare x ↔ x = 1) ∧
    (∀ x : ZMod 5, x ≠ 0 ∧ IsSquare x ↔ x = 1 ∨ x = 4) ∧
    ¬ IsSquare (2 : ZMod 3) ∧ ¬ IsSquare (2 : ZMod 5) :=
  ⟨fun _ _ => both_forms, exponent, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Arche.Lessons.Next.N1Gaussian.Two
