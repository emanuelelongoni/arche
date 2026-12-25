import Arche.Developments.AddingAndScaling.Claim1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim6

open Claim1

/-!
Certificate for the claim `m6` of `dev.lin.spaces.laws.adding-and-scaling`, stated in the section
"Why eleven?".

The field with eleven elements is `ZMod 11`, the remainders on division by 11. As in `Claim1`,
`Good a` says `a (n + 2) = a (n + 1) + a n` for all `n = 0, 1, 2, ...`.
-/

/-- The powers of `l` follow the rule exactly when `l ^ 2 = l + 1`. -/
theorem good_pow_iff {K : Type*} [CommRing K] (l : K) :
    Good (fun n => l ^ n) ↔ l ^ 2 = l + 1 := by
  constructor
  · intro h
    simpa using h 0
  · intro h n
    change l ^ (n + 2) = l ^ (n + 1) + l ^ n
    linear_combination l ^ n * h

/-- Remainders by 11: every sequence with the rule is `p 4^n + q 8^n` for exactly one pair. -/
theorem existsUnique_powers {a : ℕ → ZMod 11} (ha : Good a) :
    ∃! c : ZMod 11 × ZMod 11, ∀ n, a n = c.1 * 4 ^ n + c.2 * 8 ^ n := by
  have h11 : (11 : ZMod 11) = 0 := rfl
  have h4 : Good (fun n => (4 : ZMod 11) ^ n) := (good_pow_iff _).2 (by decide)
  have h8 : Good (fun n => (8 : ZMod 11) ^ n) := (good_pow_iff _).2 (by decide)
  refine ⟨(a 0 - 3 * (a 1 - 4 * a 0), 3 * (a 1 - 4 * a 0)), fun n => ?_, ?_⟩
  · refine congrFun (ha.ext ((h4.smul (a 0 - 3 * (a 1 - 4 * a 0))).add
      (h8.smul (3 * (a 1 - 4 * a 0)))) ?_ ?_) n
    · simp
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one]
      linear_combination (4 * a 0 - a 1) * h11
  · rintro ⟨p, q⟩ h
    have h0 := h 0
    have h1 := h 1
    simp only [pow_zero, pow_one, mul_one] at h0 h1
    refine Prod.ext ?_ ?_
    · change p = _
      linear_combination -h0 + 3 * (h1 - 4 * h0) + q * h11
    · change q = _
      linear_combination -3 * (h1 - 4 * h0) - q * h11

/-- Remainders by 11: ten consecutive terms of a sequence with the rule have the sum 0. -/
theorem sum_ten_eq_zero {a : ℕ → ZMod 11} (ha : Good a) (m : ℕ) :
    ∑ k ∈ Finset.range 10, a (m + k) = 0 := by
  have h : Good (fun k => a (m + k)) := fun n => ha (m + n)
  rw [h.sum_ten]
  exact zero_mul _

/-- The claim `m6`. -/
theorem certificate :
    -- the powers of `l` follow the rule exactly when `l ^ 2 = l + 1`
    (∀ l : ZMod 11, Good (fun n => l ^ n) ↔ l ^ 2 = l + 1) ∧
    -- this holds for 4 and for 8 and for no other remainder by 11, and for no rational number
    (∀ l : ZMod 11, l ^ 2 = l + 1 ↔ l = 4 ∨ l = 8) ∧
    (¬ ∃ l : ℚ, l ^ 2 = l + 1) ∧
    -- every sequence with the rule is `p 4^n + q 8^n` for exactly one pair `(p, q)`
    (∀ a : ℕ → ZMod 11, Good a →
      ∃! c : ZMod 11 × ZMod 11, ∀ n, a n = c.1 * 4 ^ n + c.2 * 8 ^ n) ∧
    -- ten steps lead back to 1
    ((4 : ZMod 11) ^ 10 = 1 ∧ (8 : ZMod 11) ^ 10 = 1) ∧
    -- the first ten powers of 8 are different
    (∀ i < 10, ∀ j < 10, (8 : ZMod 11) ^ i = 8 ^ j → i = j) ∧
    -- the ten powers of 4 and the ten powers of 8 have the sum 0
    (∑ k ∈ Finset.range 10, (4 : ZMod 11) ^ k = 0 ∧
      ∑ k ∈ Finset.range 10, (8 : ZMod 11) ^ k = 0) ∧
    -- any ten consecutive terms: remainders by 11, and integers
    (∀ a : ℕ → ZMod 11, Good a → ∀ m, ∑ k ∈ Finset.range 10, a (m + k) = 0) ∧
    (∀ a : ℕ → ℤ, Good a → ∀ m, (11 : ℤ) ∣ ∑ k ∈ Finset.range 10, a (m + k)) ∧
    -- among the remainders by 14, 7 times 2 is 0 (and neither 7 nor 2 is)
    ((7 : ZMod 14) * 2 = 0 ∧ (7 : ZMod 14) ≠ 0 ∧ (2 : ZMod 14) ≠ 0) := by
  refine ⟨good_pow_iff, by decide, ?_, fun a => existsUnique_powers, by decide, by decide,
    by decide, fun a => sum_ten_eq_zero, fun a ha m => ?_, by decide⟩
  · rintro ⟨l, hl⟩
    have h5 : Irrational (√5) := by
      simpa using Nat.Prime.irrational_sqrt (p := 5) Nat.prime_five
    have hl' : ((l : ℝ)) ^ 2 = l + 1 := by exact_mod_cast hl
    refine h5 ⟨|2 * l - 1|, ?_⟩
    push_cast
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linear_combination 4 * hl'
  · have h : Good (fun k => a (m + k)) := fun n => ha (m + n)
    exact ⟨a (m + 6), h.sum_ten⟩

end Arche.Developments.AddingAndScaling.Claim6
