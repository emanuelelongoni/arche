import Arche.Lessons.First.W8Digits.Expansion
import Arche.Lessons.First.W8Digits.Ten

/-!
Certificate for the claim `m3` of `dev.nt.digits.expansion.digits-to-the-left`, stated in the section
"A number that is its own square".

`Ten.pair` is the map from the `10`-adic integers to the pairs of a `2`-adic and a `5`-adic integer.
It is a ring homomorphism, so it respects sums and products; both are also stated below.
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim3

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Digits.Expansion

/-- The last five digits, from the remainder modulo `10 ^ 5`. -/
theorem last_five {x : Adic 10} {a : ℕ → ℤ} (h : IsExpansion x a) :
    rem x 5 = a 0 + 10 * a 1 + 100 * a 2 + 1000 * a 3 + 10000 * a 4 ∧
      ∀ i, 0 ≤ a i ∧ a i < 10 := by
  refine ⟨?_, fun i => by exact_mod_cast h.1 i⟩
  rw [h.2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- The claim `m3`. -/
theorem certificate :
    -- the map takes the remainders modulo 2 ^ n and modulo 5 ^ n
    (∀ (x : Adic 10) (n : ℕ), rem (Ten.pair x).1 n = rem x n % 2 ^ n ∧
      rem (Ten.pair x).2 n = rem x n % 5 ^ n) ∧
    -- it is a bijection and respects sums and products
    Function.Bijective Ten.pair ∧
    (∀ x y : Adic 10, Ten.pair (x + y) = Ten.pair x + Ten.pair y ∧
      Ten.pair (x * y) = Ten.pair x * Ten.pair y) ∧
    -- there is exactly one e with e_n = 1 modulo 2 ^ n and e_n = 0 modulo 5 ^ n for all n
    (∃! e : Adic 10, ∀ n, rem e n ≡ 1 [ZMOD 2 ^ n] ∧ rem e n ≡ 0 [ZMOD 5 ^ n]) ∧
    (∀ e : Adic 10, (∀ n, rem e n ≡ 1 [ZMOD 2 ^ n] ∧ rem e n ≡ 0 [ZMOD 5 ^ n]) →
      -- e goes to (1, 0) and 1 - e goes to (0, 1)
      Ten.pair e = (1, 0) ∧ Ten.pair (1 - e) = (0, 1) ∧
      -- the last five digits of e are 90625
      (∀ a, IsExpansion e a → a 4 = 9 ∧ a 3 = 0 ∧ a 2 = 6 ∧ a 1 = 2 ∧ a 0 = 5) ∧
      -- the last five digits of 1 - e are 09376
      (∀ a, IsExpansion (1 - e) a → a 4 = 0 ∧ a 3 = 9 ∧ a 2 = 3 ∧ a 1 = 7 ∧ a 0 = 6)) ∧
    -- the four squares
    (5 ^ 2 = 25 ∧ 25 ^ 2 = 625 ∧ 625 ^ 2 = 390625 ∧ 90625 ^ 2 = 8212890625) := by
  have full : ∀ e : Adic 10, (∀ n, rem e n ≡ 1 [ZMOD 2 ^ n] ∧ rem e n ≡ 0 [ZMOD 5 ^ n]) →
      ∀ n, Ten.IsE n (rem e n) := fun e he n =>
    ⟨⟨rem_nonneg e n, by exact_mod_cast rem_lt e n⟩, he n⟩
  refine ⟨fun x n => ⟨?_, ?_⟩, Ten.pair_bijective, fun x y => ⟨map_add _ x y, map_mul _ x y⟩, ?_,
    fun e he => ?_, by norm_num⟩
  · exact_mod_cast rem_eq_emod (Ten.cls_down (by norm_num : 2 ∣ 10) x n)
  · exact_mod_cast rem_eq_emod (Ten.cls_down (by norm_num : 5 ∣ 10) x n)
  · obtain ⟨e, he⟩ := Ten.exists_e
    exact ⟨e, fun n => (he n).2, fun y hy => Ten.pair_bijective.1
      ((Ten.pair_e (full y hy)).trans (Ten.pair_e he).symm)⟩
  · have he := full e he
    have r5 := (Ten.first_ones he).2.2.2.2.1
    refine ⟨Ten.pair_e he, ?_, fun a ha => ?_, fun a ha => ?_⟩
    · rw [map_sub, map_one, Ten.pair_e he]
      ext <;> simp
    · obtain ⟨s, d⟩ := last_five ha
      have := d 0
      have := d 1
      have := d 2
      have := d 3
      have := d 4
      omega
    · obtain ⟨s, d⟩ := last_five ha
      rw [rem_eq_emod (r := 1 - rem e 5)
        (by rw [map_sub, map_one, Int.cast_sub, cast_rem, Int.cast_one]), r5] at s
      norm_num at s
      have := d 0
      have := d 1
      have := d 2
      have := d 3
      have := d 4
      omega

end Arche.Developments.DigitsToTheLeft.Claim3
