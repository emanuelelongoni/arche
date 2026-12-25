import Arche.Lessons.First.W8Digits.Expansion

/-!
Certificate for the claim `m1` of `dev.nt.digits.expansion.digits-to-the-left`, stated in the opening
and in the section "Calculate as in school".

`Adic g` is the ring of the `g`-adic integers of the page, the systems of remainders, and
`IsExpansion x a` says that `x` has the digits `a 0, a 1, …`, counted from the right.
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim1

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Digits.Expansion Finset

/-- The last digit is `7`, all others are `6`. -/
def third (i : ℕ) : ℤ := if i = 0 then 7 else 6

theorem third_digits : Digits 10 third := fun k => by
  unfold third
  split_ifs <;> norm_num

/-- Three times the number with the last `n + 1` digits `66…67` is `2 * 10 ^ (n + 1) + 1`. -/
theorem three_mul (n : ℕ) :
    3 * ∑ i ∈ range (n + 1), third i * ((10 : ℕ) : ℤ) ^ i = 2 * 10 ^ (n + 1) + 1 := by
  induction n with
  | zero => simp [third]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, third, ite_eq_right n.succ_ne_zero]
    push_cast
    ring

theorem third_mul {x : Adic 10} (h : IsExpansion x third) : 3 * x = 1 := by
  refine ext_cls fun n => cls_of_le n.le_succ ?_
  have e : ((3 * rem x (n + 1) : ℤ) : ZMod (10 ^ (n + 1))) = ((1 : ℤ) : ZMod (10 ^ (n + 1))) := by
    rw [cast_eq_iff, h.2, three_mul]
    exact Int.modEq_iff_dvd.mpr ⟨-2, by push_cast; ring⟩
  push_cast at e
  rw [cast_rem] at e
  rw [map_mul, map_one, map_ofNat, e]

/-- The claim `m1`. -/
theorem certificate :
    -- the number with all digits 9 plus 1 is 0, and there is such a number
    ((∃ x : Adic 10, IsExpansion x fun _ => 9) ∧
      ∀ x : Adic 10, IsExpansion x (fun _ => 9) → x + 1 = 0) ∧
    -- there is a number with the last digit 7 and all other digits 6; it satisfies 3x = 1, and
    -- every number with 3x = 1 is this number
    ((∃ x : Adic 10, IsExpansion x third) ∧
      ∀ x : Adic 10, 3 * x = 1 ↔ IsExpansion x third) ∧
    -- no number satisfies 2x = 1
    (¬ ∃ x : Adic 10, 2 * x = 1) ∧
    -- the remainders modulo g ^ n of a sum and of a product depend only on the remainders of the
    -- two integers
    (∀ (g : ℤ) (n : ℕ), 2 ≤ g → ∀ a a' b b' : ℤ, a % g ^ n = a' % g ^ n → b % g ^ n = b' % g ^ n →
      (a + b) % g ^ n = (a' + b') % g ^ n ∧ (a * b) % g ^ n = (a' * b') % g ^ n) := by
  obtain ⟨t, ht, -⟩ := Expansion.step2 third_digits
  refine ⟨⟨⟨-1, minus_one⟩, fun x hx => ?_⟩, ⟨⟨t, ht⟩, fun x => ⟨fun h => ?_, third_mul⟩⟩, ?_,
    fun g n _ a a' b b' h k => ⟨Int.ModEq.add h k, Int.ModEq.mul h k⟩⟩
  · rw [(Expansion.step2 (g := 10) minus_one.1).unique hx minus_one, neg_add_cancel]
  · -- `x = (3 t) x = t (3 x) = t`
    have e : x = t := by
      calc x = (3 * t) * x := by rw [third_mul ht, one_mul]
        _ = t * (3 * x) := by ring
        _ = t := by rw [h, mul_one]
    rwa [e]
  · rintro ⟨x, hx⟩
    have e : ((2 * rem x 1 : ℤ) : ZMod (10 ^ 1)) = ((1 : ℤ) : ZMod (10 ^ 1)) := by
      push_cast
      rw [cast_rem]
      have := congrArg (cls 1) hx
      rwa [map_mul, map_one, map_ofNat] at this
    have := cast_eq_iff.mp e
    norm_num [Int.ModEq] at this
    omega

end Arche.Developments.DigitsToTheLeft.Claim1
