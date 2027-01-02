import Arche.Lessons.Next.N1Factoring.Digits
import Arche.Lessons.Next.N1Factoring.Values

set_option autoImplicit false

namespace Arche.Developments.ReadTheDigits.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.factoring.prime-digits.read-the-digits`: the digits of a
prime number, read as coefficients, give an irreducible polynomial.
-/

open Polynomial Finset
open Arche.Lessons.Next.N1Factoring

/-- `Irreducible` in Mathlib is what the reading calls irreducible: `f` is not `0`, `1` or `-1`, and
in every product `f = g h` one factor is `1` or `-1`. -/
theorem irreducible_iff_reading (f : ℤ[X]) : Irreducible f ↔ (f ≠ 0 ∧ f ≠ 1 ∧ f ≠ -1) ∧
    ∀ g h : ℤ[X], f = g * h → (g = 1 ∨ g = -1) ∨ (h = 1 ∨ h = -1) := by
  constructor
  · intro H
    have u := H.not_isUnit
    rw [Values.unit_iff, not_or] at u
    refine ⟨⟨H.ne_zero, u⟩, fun g h e => ?_⟩
    simpa only [Values.unit_iff] using H.isUnit_or_isUnit e
  · rintro ⟨⟨-, h1, h2⟩, H⟩
    refine ⟨fun u => ((Values.unit_iff f).1 u).elim h1 h2, fun g h e => ?_⟩
    simpa only [Values.unit_iff] using H g h e

/-- The number with the digits `L`, the last digit first, is the sum of the digits times powers. -/
theorem ofDigits_eq_sum (b : ℕ) (L : List ℕ) :
    Nat.ofDigits b L = ∑ i ∈ range L.length, L.getD i 0 * b ^ i := by
  induction L with
  | nil => simp
  | cons d L ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- The claim `m1`. First part: `r` is a prime number, `r = a_n 10^n + ⋯ + a_0` with `n ≥ 1`, all
`a_i` from `0` to `9` and `a_n ≠ 0`; then `a_n X^n + ⋯ + a_0` is irreducible in `ℤ[X]`. Second part:
the same with the list of decimal digits of `r` that Lean computes, where `r ≥ 10` says that there
are at least two digits. Third part: `2027` is prime, its digits are `2, 0, 2, 7`, and
`2X³ + 2X + 7` has the value `2027` at `10` and is irreducible. Last part: the meaning of
irreducible in words. -/
theorem certificate :
    (∀ (r n : ℕ) (a : ℕ → ℕ), r.Prime → 1 ≤ n → (∀ i ≤ n, a i ≤ 9) → a n ≠ 0 →
      r = ∑ i ∈ range (n + 1), a i * 10 ^ i →
      Irreducible (∑ i ∈ range (n + 1), C (a i : ℤ) * X ^ i : ℤ[X])) ∧
    (∀ r : ℕ, r.Prime → 10 ≤ r → 2 ≤ (Nat.digits 10 r).length ∧
      Irreducible (∑ i ∈ range (Nat.digits 10 r).length,
        C (((Nat.digits 10 r).getD i 0 : ℕ) : ℤ) * X ^ i : ℤ[X])) ∧
    (Nat.Prime 2027 ∧ Nat.digits 10 2027 = [7, 2, 0, 2] ∧
      (2 * X ^ 3 + 2 * X + 7 : ℤ[X]).eval 10 = 2027 ∧
      Irreducible (2 * X ^ 3 + 2 * X + 7 : ℤ[X])) ∧
    (∀ f : ℤ[X], Irreducible f ↔ (f ≠ 0 ∧ f ≠ 1 ∧ f ≠ -1) ∧
      ∀ g h : ℤ[X], f = g * h → (g = 1 ∨ g = -1) ∨ (h = 1 ∨ h = -1)) := by
  have main : ∀ (r n : ℕ) (a : ℕ → ℕ), r.Prime → 1 ≤ n → (∀ i ≤ n, a i ≤ 9) → a n ≠ 0 →
      r = ∑ i ∈ range (n + 1), a i * 10 ^ i →
      Irreducible (∑ i ∈ range (n + 1), C (a i : ℤ) * X ^ i : ℤ[X]) := by
    intro r n a pr hn ha top sum
    refine Digits.irreducible (b := 10) (by norm_num) ?_ pr ha (by omega) sum
    calc 10 ≤ 10 ^ n := Nat.le_self_pow (by omega) 10
      _ ≤ a n * 10 ^ n := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ r := by
        rw [sum]
        exact single_le_sum (f := fun i => a i * 10 ^ i) (fun _ _ => Nat.zero_le _)
          (self_mem_range_succ n)
  refine ⟨main, ?_, ⟨Digits.primeDigits.2.1.1, by norm_num, by norm_num,
    Digits.primeDigits.2.1.2⟩, irreducible_iff_reading⟩
  intro r pr hr
  have len : 2 ≤ (Nat.digits 10 r).length := by
    by_contra! h
    have := Nat.lt_base_pow_length_digits (b := 10) (m := r) (by norm_num)
    have : 10 ^ (Nat.digits 10 r).length ≤ 10 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨len, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, (Nat.digits 10 r).length = n + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have key := main r n (fun i => (Nat.digits 10 r).getD i 0) pr (by omega) ?_ ?_ ?_
  · rw [hn]
    exact key
  · intro i hi
    have hi' : i < (Nat.digits 10 r).length := by omega
    have := Nat.digits_lt_base (b := 10) (m := r) (by norm_num) (List.getElem_mem hi')
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    omega
  · have hi' : n < (Nat.digits 10 r).length := by omega
    have := Nat.getLast_digit_ne_zero 10 (m := r) (by omega)
    rw [List.getLast_eq_getElem] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    simpa only [hn, Nat.add_sub_cancel] using this
  · rw [← hn, ← ofDigits_eq_sum, Nat.ofDigits_digits]

end Arche.Developments.ReadTheDigits.Claim1
