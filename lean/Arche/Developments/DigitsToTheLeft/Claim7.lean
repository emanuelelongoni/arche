import Mathlib.Algebra.Order.Ring.Defs
import Arche.Lessons.First.W8Digits.Expansion

/-!
Certificate for the claim `m7` of `dev.nt.digits.expansion.digits-to-the-left`, stated in the table
and in the margin note on order.
-/

set_option autoImplicit false

namespace Arche.Developments.DigitsToTheLeft.Claim7

open Arche.Lessons.First.W8Digits Arche.Lessons.First.W8Digits.System
open Arche.Lessons.First.W8Digits.Expansion

/-- A solution of `r ^ 2 ≡ -6` modulo `7 ^ (n + 1)` can be continued. -/
theorem continued {r : ℤ} {n : ℕ} (h : r ^ 2 ≡ -6 [ZMOD 7 ^ (n + 1)]) :
    ∃ s : ℤ, s ^ 2 ≡ -6 [ZMOD 7 ^ (n + 1 + 1)] ∧ s ≡ r [ZMOD 7 ^ (n + 1)] := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  -- `7` does not divide `2 r`, since `r ^ 2 ≡ 1` modulo `7`
  have h7 : r ^ 2 ≡ -6 [ZMOD 7] := h.of_dvd (dvd_pow_self 7 n.succ_ne_zero)
  have cases : r % 7 = 1 ∨ r % 7 = 6 := by
    have e : r ^ 2 % 7 = (r % 7) ^ 2 % 7 := (Int.mod_modEq r 7).symm.pow 2
    rw [Int.ModEq, e] at h7
    have l := Int.emod_nonneg r (by norm_num : (7 : ℤ) ≠ 0)
    have u := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 7)
    generalize r % 7 = m at *
    interval_cases m <;> simp_all
  have inv : ∃ t : ℤ, (7 : ℤ) ∣ q + 2 * r * t := by
    rcases cases with c | c
    · obtain ⟨k, hk⟩ : ∃ k, r = 7 * k + 1 := ⟨r / 7, by omega⟩
      exact ⟨3 * q, q + 6 * k * q, by rw [hk]; ring⟩
    · obtain ⟨k, hk⟩ : ∃ k, r = 7 * k - 1 := ⟨r / 7 + 1, by omega⟩
      exact ⟨4 * q, 8 * k * q - q, by rw [hk]; ring⟩
  obtain ⟨t, w, hw⟩ := inv
  refine ⟨r + 7 ^ (n + 1) * t, (Int.modEq_iff_dvd.mpr ⟨w + 7 ^ n * t ^ 2, ?_⟩).symm,
    (Int.modEq_iff_dvd.mpr ⟨t, by ring⟩).symm⟩
  linear_combination hq + 7 ^ (n + 1) * hw

/-- `-6` is a square in the `7`-adic integers. -/
theorem square : ∃ x : Adic 7, x ^ 2 = -6 := by
  choose f hf using fun (n : ℕ) (r : {r : ℤ // r ^ 2 ≡ -6 [ZMOD 7 ^ (n + 1)]}) => continued r.2
  let s : ∀ n, {r : ℤ // r ^ 2 ≡ -6 [ZMOD 7 ^ (n + 1)]} := fun n =>
    Nat.rec ⟨1, by decide⟩ (fun n r => ⟨f n r, (hf n r).1⟩) n
  have hs : ∀ n, (s (n + 1)).1 ≡ (s n).1 [ZMOD 7 ^ (n + 1)] := fun n => (hf n (s n)).2
  refine ⟨mk (fun n => (s n).1) fun n => ?_, ext_cls fun n => ?_⟩
  · exact_mod_cast (hs n).of_dvd (pow_dvd_pow 7 n.le_succ)
  · rw [map_pow, cls_mk]
    have : (((s n).1 ^ 2 : ℤ) : ZMod (7 ^ n)) = ((-6 : ℤ) : ZMod (7 ^ n)) :=
      cast_eq_iff.mpr (by exact_mod_cast (s n).2.of_dvd (pow_dvd_pow 7 n.le_succ))
    push_cast at this
    rw [this, map_neg, map_ofNat]

/-- No linear order on `Adic 7` fits sums and products, even if one asks only that `≤` is kept
when a number is added, and that products of numbers `≥ 0` are `≥ 0`. -/
theorem no_order (o : LinearOrder (Adic 7)) (add : ∀ x y z : Adic 7, x ≤ y → x + z ≤ y + z)
    (mul : ∀ x y : Adic 7, 0 ≤ x → 0 ≤ y → 0 ≤ x * y) : False := by
  -- squares are not negative
  have sq : ∀ x : Adic 7, 0 ≤ x ^ 2 := fun x => by
    rcases le_total 0 x with h | h
    · rw [sq]
      exact mul x x h h
    · have := add _ _ (-x) h
      rw [add_neg_cancel, zero_add] at this
      rw [← neg_sq, _root_.sq]
      exact mul _ _ this this
  have sum : ∀ x y : Adic 7, 0 ≤ x → 0 ≤ y → 0 ≤ x + y := fun x y hx hy => by
    have := add _ _ y hx
    rw [zero_add] at this
    exact hy.trans this
  have one : (0 : Adic 7) ≤ 1 := by simpa using sq 1
  have six : (0 : Adic 7) ≤ 6 := by
    have two := sum _ _ one one
    have := sum _ _ (sum _ _ two two) two
    norm_num at this
    exact this
  obtain ⟨x, hx⟩ := square
  have neg : (0 : Adic 7) ≤ -6 := hx ▸ sq x
  have le := add _ _ 6 neg
  rw [zero_add, neg_add_cancel] at le
  have e : ((6 : ℤ) : Adic 7) = ((0 : ℤ) : Adic 7) := by
    push_cast
    exact le_antisymm le six
  exact absurd (integers e) (by norm_num)

/-- The claim `m7`. -/
theorem certificate :
    -- no linear order on ℤ_7 is kept when a number is added and has positive products of positive
    -- numbers (sums of positive numbers are then positive too)
    (¬ ∃ o : LinearOrder (Adic 7), (∀ x y z : Adic 7, o.lt x y → o.lt (x + z) (y + z)) ∧
      ∀ x y : Adic 7, o.lt 0 x → o.lt 0 y → o.lt 0 (x * y)) ∧
    -- the same with ≤ in the place of <
    (¬ ∃ o : LinearOrder (Adic 7), (∀ x y z : Adic 7, o.le x y → o.le (x + z) (y + z)) ∧
      ∀ x y : Adic 7, o.le 0 x → o.le 0 y → o.le 0 (x * y)) ∧
    -- -6 is a square in ℤ_7
    (∃ x : Adic 7, x ^ 2 = -6) ∧
    -- different sequences of digits give different g-adic integers
    (∀ (g : ℕ) [g.AtLeastTwo] (x y : Adic g) (a b : ℕ → ℤ), IsExpansion x a → IsExpansion y b →
      a ≠ b → x ≠ y) := by
  refine ⟨?_, fun ⟨o, add, mul⟩ => no_order o add mul, square, fun g _ x y a b ha hb ne e => ?_⟩
  · rintro ⟨o, add, mul⟩
    refine no_order o (fun x y z h => ?_) fun x y hx hy => ?_
    · rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (add x y z h).le
    · rcases hx.eq_or_lt with rfl | hx
      · rw [zero_mul]
      · rcases hy.eq_or_lt with rfl | hy
        · rw [mul_zero]
        · exact (mul x y hx hy).le
  · subst e
    exact ne ((Expansion.step1 x).unique ha hb)

end Arche.Developments.DigitsToTheLeft.Claim7
