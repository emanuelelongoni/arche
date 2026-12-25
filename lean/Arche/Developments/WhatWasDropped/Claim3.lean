import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.deriv.newton.what-was-dropped`, stated in the section
"A bad start". A fraction `a/b` is kept as the pair `(a, b)`, and is not reduced.
-/

/-- The step on numerators and denominators. -/
def step (q : ℤ × ℤ) : ℤ × ℤ := (q.1 ^ 2 + 2 * q.2 ^ 2, 2 * q.1 * q.2)

/-- `a² - 2b²`, the number that tells how wrong `a/b` is. -/
def wrong (q : ℤ × ℤ) : ℤ := q.1 ^ 2 - 2 * q.2 ^ 2

theorem wrong_step (q : ℤ × ℤ) : wrong (step q) = wrong q ^ 2 := by
  unfold wrong step; ring

theorem wrong_walk (q : ℤ × ℤ) (k : ℕ) : wrong (step^[k] q) = wrong q ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', wrong_step, ih, ← pow_mul, pow_succ]

theorem prime7 : Prime (7 : ℤ) := by norm_num

/-- If 7 divides `a² - 2b²` but not `b`, it does not divide `a`. -/
theorem numerator {a b : ℤ} (h : 7 ∣ a ^ 2 - 2 * b ^ 2) (hb : ¬ 7 ∣ b) : ¬ 7 ∣ a := by
  intro ha
  have h1 : (7 : ℤ) ∣ 2 * b ^ 2 := by
    have := dvd_sub (dvd_pow ha two_ne_zero) h
    simpa using this
  rcases prime7.dvd_or_dvd h1 with h2 | h2
  · norm_num at h2
  · exact hb (prime7.dvd_of_dvd_pow h2)

/-- And so it does not divide the next denominator. -/
theorem denominator {a b : ℤ} (h : 7 ∣ a ^ 2 - 2 * b ^ 2) (hb : ¬ 7 ∣ b) : ¬ 7 ∣ 2 * a * b := by
  intro h1
  rcases prime7.dvd_or_dvd h1 with h2 | h2
  · rcases prime7.dvd_or_dvd h2 with h3 | h3
    · norm_num at h3
    · exact numerator h hb h3
  · exact hb h2

theorem walk (k : ℕ) : wrong (step^[k] (3, 1)) = 7 ^ 2 ^ k := by
  rw [wrong_walk]; norm_num [wrong]

theorem walk_dvd (k : ℕ) : 7 ∣ wrong (step^[k] (3, 1)) := by
  rw [walk]; exact dvd_pow_self _ (by positivity)

theorem walk_denominator (k : ℕ) : ¬ 7 ∣ (step^[k] (3, 1)).2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact denominator (walk_dvd k) ih

/-- The walk finds the solutions: if `u` does the work of `1/b_k` modulo `7^(2^k)`, then `a_k u` has a
square that agrees with 2. -/
theorem found (k : ℕ) : (∃ u : ℤ, (step^[k] (3, 1)).2 * u ≡ 1 [ZMOD 7 ^ 2 ^ k]) ∧
    ∀ u : ℤ, (step^[k] (3, 1)).2 * u ≡ 1 [ZMOD 7 ^ 2 ^ k] →
      ((step^[k] (3, 1)).1 * u) ^ 2 ≡ 2 [ZMOD 7 ^ 2 ^ k] := by
  have w := walk k
  have d := walk_denominator k
  generalize step^[k] (3, 1) = q at w d
  obtain ⟨a, b⟩ := q
  dsimp only [wrong] at *
  constructor
  · have c : IsCoprime b (7 ^ 2 ^ k) :=
      ((prime7.coprime_iff_not_dvd.2 d).symm).pow_right
    obtain ⟨u, v, h⟩ := c
    refine ⟨u, (Int.modEq_iff_dvd.2 ⟨v, ?_⟩)⟩
    linear_combination -h
  · intro u hu
    obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.1 hu
    refine Int.modEq_iff_dvd.2 ⟨2 * v * (1 + b * u) - u ^ 2, ?_⟩
    linear_combination (-(u ^ 2)) * w + 2 * (1 + b * u) * hv

/-- The claim `m3`. -/
theorem certificate :
    -- the walk from 3
    (∀ k : ℕ, (step^[k] (3, 1)).1 ^ 2 - 2 * (step^[k] (3, 1)).2 ^ 2 = 7 ^ 2 ^ k ∧
      ¬ 7 ∣ (step^[k] (3, 1)).1 ∧ ¬ 7 ∣ (step^[k] (3, 1)).2) ∧
    -- why no denominator is divisible by 7
    (∀ a b : ℤ, 7 ∣ a ^ 2 - 2 * b ^ 2 → ¬ 7 ∣ b → ¬ 7 ∣ a ∧ ¬ 7 ∣ 2 * a * b) ∧
    -- the walk from 1
    (∀ k : ℕ, 1 ≤ k → (step^[k] (1, 1)).1 ^ 2 - 2 * (step^[k] (1, 1)).2 ^ 2 = 1) ∧
    ¬ (7 : ℤ) ∣ 1 ∧
    -- the calculations with remainders
    (6 * 41 = 5 * 49 + 1 ∧ 11 * 41 % 49 = 10 ∧ 132 * 2166 % 7 ^ 4 = 193 ∧
      3 ^ 2 = 2 + 7 ∧ 10 ^ 2 = 2 + 2 * 7 ^ 2 ∧ 2166 ^ 2 = 2 + 1954 * 7 ^ 4) ∧
    -- the walk finds numbers whose squares agree with 2 modulo `7^(2^k)`
    (∀ k : ℕ, (∃ u : ℤ, (step^[k] (3, 1)).2 * u ≡ 1 [ZMOD 7 ^ 2 ^ k]) ∧
      ∀ u : ℤ, (step^[k] (3, 1)).2 * u ≡ 1 [ZMOD 7 ^ 2 ^ k] →
        ((step^[k] (3, 1)).1 * u) ^ 2 ≡ 2 [ZMOD 7 ^ 2 ^ k]) ∧
    -- so there are such numbers for every power of 7, but none whose square is 2
    (∀ n : ℕ, ∃ x : ℤ, x ^ 2 ≡ 2 [ZMOD 7 ^ n]) ∧ ¬ ∃ x : ℤ, x ^ 2 = 2 := by
  refine ⟨fun k => ⟨walk k, numerator (walk_dvd k) (walk_denominator k), walk_denominator k⟩,
    fun a b h hb => ⟨numerator h hb, denominator h hb⟩, fun k hk => ?_, by norm_num, by norm_num,
    found, fun n => ?_, ?_⟩
  · have h := wrong_walk (1, 1) k
    have e : Even (2 ^ k) := (even_two.pow_of_ne_zero (by omega))
    rw [show wrong (1, 1) = -1 by norm_num [wrong], e.neg_one_pow] at h
    exact h
  · obtain ⟨⟨u, hu⟩, h⟩ := found n
    exact ⟨_, (h u hu).of_dvd (pow_dvd_pow _ n.lt_two_pow_self.le)⟩
  · rintro ⟨x, hx⟩
    have h1 : x < 2 := by nlinarith
    have h2 : -2 < x := by nlinarith
    interval_cases x <;> norm_num at hx

end Arche.Developments.WhatWasDropped.Claim3
