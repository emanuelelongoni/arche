import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! Numbers that need many fourth powers (`x.nt.remainders.fourth-powers`). -/

namespace Arche.Lessons.Next.N5Remainders.FourthPowers
open Finset

/-- Step 1, even bases. -/
lemma even_base {x : ℤ} (h : Even x) : x ^ 4 ≡ 0 [ZMOD 16] := by
  obtain ⟨y, rfl⟩ := h
  exact Int.modEq_zero_iff_dvd.mpr ⟨y ^ 4, by ring⟩

/-- Step 1, odd bases: `x⁴ - 1 = (x - 1)(x + 1)(x² + 1)`, where `8` divides the product of the first
two factors and the last factor is even. -/
lemma odd_base {x : ℤ} (h : Odd x) : x ^ 4 ≡ 1 [ZMOD 16] := by
  have eight : (8 : ℤ) ∣ (x - 1) * (x + 1) := by
    obtain ⟨y, rfl⟩ := h
    rcases Int.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have two : (2 : ℤ) ∣ x ^ 2 + 1 := (h.pow.add_odd odd_one).two_dvd
  have d := mul_dvd_mul eight two
  refine (Int.modEq_iff_dvd.mpr ?_).symm
  have e : x ^ 4 - 1 = (x - 1) * (x + 1) * (x ^ 2 + 1) := by ring
  rw [e]
  exact d

/-- The number of odd bases. -/
def odds {s : ℕ} (x : Fin s → ℤ) : ℕ := (univ.filter fun i => Odd (x i)).card

lemma odds_le {s : ℕ} (x : Fin s → ℤ) : odds x ≤ s := by
  simpa [odds] using card_filter_le (univ : Finset (Fin s)) fun i => Odd (x i)

/-- A sum of fourth powers is congruent to the number of odd bases modulo `16`. -/
lemma sum_mod {s : ℕ} (x : Fin s → ℤ) : ∑ i, x i ^ 4 ≡ odds x [ZMOD 16] := by
  have e : (odds x : ℤ) = ∑ i, if Odd (x i) then 1 else 0 := by
    rw [odds, card_filter]
    push_cast
    rfl
  rw [e]
  refine Int.modEq_iff_dvd.mpr ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun i _ => Int.modEq_iff_dvd.mp ?_
  split_ifs with h
  · exact odd_base h
  · exact even_base (Int.not_odd_iff_even.mp h)

/-- Step 2. -/
lemma fifteen {n : ℤ} (hn : n ≡ 15 [ZMOD 16]) {s : ℕ} {x : Fin s → ℤ} (h : ∑ i, x i ^ 4 = n) :
    15 ≤ s := by
  have m : (odds x : ℤ) ≡ 15 [ZMOD 16] := (sum_mod x).symm.trans (by rw [h]; exact hn)
  have le := odds_le x
  have : (odds x : ℤ) % 16 = 15 := m
  omega

/-- Step 3. The number `31` is not a sum of `15` fourth powers. -/
lemma thirty_one : ¬ ∃ x : Fin 15 → ℤ, ∑ i, x i ^ 4 = 31 := by
  rintro ⟨x, h⟩
  have nn : ∀ i, 0 ≤ x i ^ 4 := fun i => by positivity
  -- the summands are `0`, `1` and `16`
  have three : ∀ i, x i ^ 4 = 0 ∨ x i ^ 4 = 1 ∨ x i ^ 4 = 16 := by
    intro i
    have le : x i ^ 4 ≤ 31 := h ▸ single_le_sum (fun j _ => nn j) (mem_univ i)
    have small : |x i| < 3 := by
      by_contra hc
      have := pow_le_pow_left₀ (by norm_num) (not_lt.mp hc) 4
      rw [(show Even 4 by decide).pow_abs] at this
      omega
    obtain ⟨lo, hi⟩ := abs_lt.mp small
    generalize x i = y at lo hi
    interval_cases y <;> norm_num
  -- the summands `16` and the others
  set T := univ.filter fun i => x i ^ 4 = 16
  set R := univ.filter fun i => ¬ x i ^ 4 = 16
  have cards : T.card + R.card = 15 := by
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin 15)))
      fun i => x i ^ 4 = 16
  have split : ∑ i ∈ T, x i ^ 4 + ∑ i ∈ R, x i ^ 4 = 31 := by
    rw [← h]
    exact sum_filter_add_sum_filter_not _ _ _
  have big : ∑ i ∈ T, x i ^ 4 = 16 * T.card := by
    rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_comm]
  have rest : ∑ i ∈ R, x i ^ 4 ≤ R.card := by
    have := sum_le_card_nsmul R (fun i => x i ^ 4) 1 fun i hi => by
      have := (mem_filter.mp hi).2
      have := three i
      omega
    simpa using this
  have rest0 : 0 ≤ ∑ i ∈ R, x i ^ 4 := sum_nonneg fun i _ => nn i
  -- `16` occurs at most once
  have once : T.card = 0 ∨ T.card = 1 := by omega
  rcases once with h0 | h1
  · omega -- the sum is at most `15`
  · omega -- the sum is at most `16 + 14`

/-- Step 4. If `16 n` is a sum of `15` fourth powers, so is `n`. -/
lemma descend {n : ℤ} (h : ∃ x : Fin 15 → ℤ, ∑ i, x i ^ 4 = 16 * n) :
    ∃ x : Fin 15 → ℤ, ∑ i, x i ^ 4 = n := by
  obtain ⟨x, hx⟩ := h
  have zero : odds x = 0 := by
    have m : (odds x : ℤ) ≡ 0 [ZMOD 16] :=
      (sum_mod x).symm.trans (by rw [hx]; exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
    have : (odds x : ℤ) % 16 = 0 := m
    have := odds_le x
    omega
  have all : ∀ i, ∃ y, x i = 2 * y := fun i => by
    have := (filter_eq_empty_iff.mp (card_eq_zero.mp zero)) (mem_univ i)
    exact (Int.not_odd_iff_even.mp this).two_dvd
  choose y hy using all
  refine ⟨y, ?_⟩
  have e : ∑ i, x i ^ 4 = 16 * ∑ i, y i ^ 4 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hy i]; ring
  exact mul_left_cancel₀ (by norm_num : (16 : ℤ) ≠ 0) (e.symm.trans hx)

/-- `x.nt.remainders.fourth-powers.solution`: the remainders of the fourth powers, (a) and (b). -/
theorem fourth_powers :
    ((∀ x : ℤ, Even x → x ^ 4 % 16 = 0) ∧ ∀ x : ℤ, Odd x → x ^ 4 % 16 = 1) ∧
    (∀ n : ℤ, 0 ≤ n → n ≡ 15 [ZMOD 16] → ∀ s : ℕ, s < 15 → ¬ ∃ x : Fin s → ℤ, ∑ i, x i ^ 4 = n) ∧
    ∀ r : ℕ, ¬ ∃ x : Fin 15 → ℤ, ∑ i, x i ^ 4 = 31 * 16 ^ r := by
  refine ⟨⟨fun x h => even_base h, fun x h => odd_base h⟩, fun n _ hn s hs h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h
    exact absurd (fifteen hn hx) (by omega)
  · -- Step 5: take the smallest `r`
    classical
    by_contra hex
    have hex : ∃ r : ℕ, ∃ x : Fin 15 → ℤ, ∑ i, x i ^ 4 = 31 * 16 ^ r := by
      simpa only [not_forall, not_not] using hex
    have least := fun r' => Nat.find_min hex (m := r')
    have found := Nat.find_spec hex
    generalize Nat.find hex = r at least found
    cases r with
    | zero => exact thirty_one (by simpa using found)
    | succ r =>
      refine least r (Nat.lt_succ_self r) (descend ?_)
      obtain ⟨x, hx⟩ := found
      exact ⟨x, by rw [hx]; ring⟩

end Arche.Lessons.Next.N5Remainders.FourthPowers
