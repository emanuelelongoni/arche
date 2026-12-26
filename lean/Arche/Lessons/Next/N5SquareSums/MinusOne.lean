import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Minus one is a sum of two squares modulo a prime -/

namespace Arche.Lessons.Next.N5SquareSums.MinusOne
open Finset

/-- The squares of `0, 1, …, (p-1)/2` have different remainders: for `a < a'` the prime `p` divides
neither `a' - a` nor `a' + a`. -/
theorem squares_differ {p : ℕ} (hp : p.Prime) {a a' : ℕ} (h : a < a') (h' : a' ≤ (p - 1) / 2) :
    (a : ZMod p) ^ 2 ≠ (a' : ZMod p) ^ 2 := by
  intro e
  have d : (p : ℤ) ∣ ((a' : ℤ) - a) * (a' + a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination -e
  have pos := hp.pos
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d with d | d
  · have := Int.le_of_dvd (by omega) d
    omega
  · have := Int.le_of_dvd (by omega) d
    omega

/-- Step 1. The remainders of the `a²` and those of the `-1 - b²` are together `p + 1`, so one
occurs in both sets. -/
theorem step1 {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ a b : ℕ, a ≤ (p - 1) / 2 ∧ b ≤ (p - 1) / 2 ∧ (a : ZMod p) ^ 2 = -1 - (b : ZMod p) ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have po : p % 2 = 1 := hp.eq_two_or_odd.resolve_left odd
  let I := range ((p - 1) / 2 + 1)
  let A := I.image fun a : ℕ => (a : ZMod p) ^ 2
  let B := I.image fun b : ℕ => -1 - (b : ZMod p) ^ 2
  have inj : Set.InjOn (fun a : ℕ => (a : ZMod p) ^ 2) I := by
    intro a ha b hb e
    have ha := mem_range.mp ha
    have hb := mem_range.mp hb
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e (squares_differ hp h (by omega))
    · exact h
    · exact absurd e.symm (squares_differ hp h (by omega))
  have cA : #A = (p + 1) / 2 := by
    rw [card_image_of_injOn inj, card_range]; omega
  have cB : #B = (p + 1) / 2 := by
    rw [card_image_of_injOn fun a ha b hb e => inj ha hb (sub_right_injective e), card_range]
    omega
  have nd : ¬ Disjoint A B := by
    intro d
    have := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint d, cA, cB, ZMod.card] at this
    omega
  obtain ⟨x, hA, hB⟩ := not_disjoint_iff.mp nd
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
  obtain ⟨b, hb, e⟩ := mem_image.mp hB
  exact ⟨a, b, by have := mem_range.mp ha; omega, by have := mem_range.mp hb; omega, e.symm⟩

/-- nt.counting-squares.minus-one.proof -/
theorem minus_one {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ a b m : ℤ, (|a| : ℝ) < p / 2 ∧ (|b| : ℝ) < p / 2 ∧ 1 ≤ m ∧ m < p ∧
      a ^ 2 + b ^ 2 + 1 = m * p := by
  obtain ⟨a, b, ha, hb, e⟩ := step1 hp odd
  have pos := hp.pos
  have small (c : ℕ) (hc : c ≤ (p - 1) / 2) : (|((c : ℤ) : ℝ)|) < p / 2 := by
    have : 2 * c < p := by omega
    have : (2 : ℝ) * c < p := by exact_mod_cast this
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    linarith
  -- Step 2: the size of the multiple
  obtain ⟨m, hm⟩ : (p : ℤ) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination e
  have ha' : 2 * (a : ℤ) ≤ p - 1 := by omega
  have hb' : 2 * (b : ℤ) ≤ p - 1 := by omega
  have p2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have bound : 4 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + 1) ≤ 2 * (p - 1) ^ 2 + 4 := by nlinarith
  have lt : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + 1 < p ^ 2 := by nlinarith
  have mpos : 0 < m := pos_of_mul_pos_right (by rw [← hm]; positivity : 0 < (p : ℤ) * m) (by omega)
  have mlt : m < p := lt_of_mul_lt_mul_left (by rw [← hm, ← sq]; exact lt) (by omega : (0:ℤ) ≤ p)
  exact ⟨a, b, m, small a ha, small b hb, mpos, mlt, by rw [hm, mul_comm]⟩

end Arche.Lessons.Next.N5SquareSums.MinusOne
