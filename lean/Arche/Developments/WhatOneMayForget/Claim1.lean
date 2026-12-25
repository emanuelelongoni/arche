import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim1

/-!
Certificate for the claim `m1` of `dev.alg.structures.quotient.what-one-may-forget`, stated in the
opening. "It depends only on" says that there is a rule which gives the value from the two values.
-/

/-- The digits of a natural number as one writes them, the first digit first. The number 0 is
written with one digit. (Mathlib's `Nat.digits` begins with the last digit and gives 0 none.) -/
def written (n : ℕ) : List ℕ := if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- The last digit. -/
def last (n : ℕ) : ℕ := (written n).getLastD 0

/-- The first digit. -/
def first (n : ℕ) : ℕ := (written n).headD 0

/-- The number of digits. -/
def count (n : ℕ) : ℕ := (written n).length

/-- The last digit is the remainder modulo 10. -/
theorem last_eq (n : ℕ) : last n = n % 10 := by
  unfold last written
  split_ifs with h
  · simp [h]
  · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h)]
    simp

/-- The number of digits is one more than the exponent of the largest power of 10 below. -/
theorem count_eq (n : ℕ) : count n = Nat.log 10 n + 1 := by
  unfold count written
  split_ifs with h
  · simp [h]
  · rw [List.length_reverse, Nat.length_digits 10 n (by norm_num) h]

/-- Larger numbers never have fewer digits. -/
theorem count_mono : Monotone count := fun a b h => by
  rw [count_eq, count_eq]
  exact Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- The claim `m1`. -/
theorem certificate :
    -- the last digit of a sum and of a product depends only on the last digits: it is the last
    -- digit of the sum, or product, of the last digits
    ((∃ rule : ℕ → ℕ → ℕ, ∀ a b, last (a + b) = rule (last a) (last b)) ∧
      (∃ rule : ℕ → ℕ → ℕ, ∀ a b, last (a * b) = rule (last a) (last b)) ∧
      (∀ a b, last (a + b) = last (last a + last b)) ∧
      ∀ a b, last (a * b) = last (last a * last b)) ∧
    -- the example of the opening: `4 * 3 = 12` tells the last digit
    (last 735914 = 4 ∧ last 208653 = 3 ∧ last (4 * 3) = 2 ∧ last (735914 * 208653) = 2) ∧
    -- the first digits 7 and 2 do not tell the first digit of the product
    ((first 735914 = 7 ∧ first 208653 = 2) ∧ (first 70 = 7 ∧ first 20 = 2) ∧
      (first 79 = 7 ∧ first 29 = 2) ∧ 70 * 20 = 1400 ∧ 79 * 29 = 2291 ∧
      first 1400 = 1 ∧ first 2291 = 2 ∧
      ¬ ∃ rule : ℕ → ℕ → ℕ, ∀ a b, first (a * b) = rule (first a) (first b)) ∧
    -- the numbers of digits do not tell the number of digits of the sum
    (count 1 = 1 ∧ count 5 = 1 ∧ count (1 + 1) = 1 ∧ count (5 + 5) = 2 ∧
      ¬ ∃ rule : ℕ → ℕ → ℕ, ∀ a b, count (a + b) = rule (count a) (count b)) ∧
    -- the number of digits of the larger of two numbers; 0 has one digit
    (count 0 = 1 ∧ (∀ a b, a ≤ b → count a ≤ count b) ∧
      ∀ a b, count (max a b) = max (count a) (count b)) := by
  have hadd (a b : ℕ) : last (a + b) = last (last a + last b) := by
    simp only [last_eq]; exact Nat.add_mod a b 10
  have hmul (a b : ℕ) : last (a * b) = last (last a * last b) := by
    simp only [last_eq]; exact Nat.mul_mod a b 10
  have f1 : first 735914 = 7 := by norm_num [first, written]
  have f2 : first 208653 = 2 := by norm_num [first, written]
  have f3 : first 70 = 7 := by norm_num [first, written]
  have f4 : first 20 = 2 := by norm_num [first, written]
  have f5 : first 79 = 7 := by norm_num [first, written]
  have f6 : first 29 = 2 := by norm_num [first, written]
  have f7 : first 1400 = 1 := by norm_num [first, written]
  have f8 : first 2291 = 2 := by norm_num [first, written]
  have c1 : count 1 = 1 := by norm_num [count, written]
  have c5 : count 5 = 1 := by norm_num [count, written]
  have c2 : count (1 + 1) = 1 := by norm_num [count, written]
  have c10 : count (5 + 5) = 2 := by norm_num [count, written]
  refine ⟨⟨⟨fun x y => last (x + y), hadd⟩, ⟨fun x y => last (x * y), hmul⟩, hadd, hmul⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨⟨f1, f2⟩, ⟨f3, f4⟩, ⟨f5, f6⟩, by norm_num, by norm_num, f7, f8, ?_⟩,
    ⟨c1, c5, c2, c10, ?_⟩, ⟨rfl, fun _ _ h => count_mono h, fun _ _ => count_mono.map_max⟩⟩
  iterate 4 rw [last_eq]
  · rintro ⟨rule, h⟩
    have h1 := h 70 20
    have h2 := h 79 29
    rw [f3, f4, show 70 * 20 = 1400 by norm_num, f7] at h1
    rw [f5, f6, show 79 * 29 = 2291 by norm_num, f8, ← h1] at h2
    exact absurd h2 (by norm_num)
  · rintro ⟨rule, h⟩
    have h1 := h 1 1
    have h2 := h 5 5
    rw [c1, c2] at h1
    rw [c5, c10, ← h1] at h2
    exact absurd h2 (by norm_num)

end Arche.Developments.WhatOneMayForget.Claim1
