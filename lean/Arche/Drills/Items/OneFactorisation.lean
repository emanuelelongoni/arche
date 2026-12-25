import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Arche.Lessons.First.W8Division.Exponents

/-! Certificates for the fixed drills of `dev.nt.division.exponents.one-factorisation`.

`M` is the world of the positive integers with the remainder `1` on division by `4`, `E` the world of
`1` and the positive even integers. `Indecomposable W n` says that `n` is in the world `W`, is not `1`,
and is not a product of two members of `W` other than `1`: it cannot be split there. `v p n` is the
largest `e` for which `p ^ e` divides `n`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OneFactorisation

open Arche.Lessons.First.W8Division.Factorisation Arche.Lessons.First.W8Division.Exponents

/-- `s` is a way to write `n` in the world `W` as a product of numbers that cannot be split. In a
multiset the order does not count. -/
def IsWay (W : Set ℕ) (n : ℕ) (s : Multiset ℕ) : Prop :=
  (∀ x ∈ s, Indecomposable W x) ∧ s.prod = n

/-- `a` divides `b` in the world `W`: the quotient is in `W`. -/
def DividesIn (W : Set ℕ) (a b : ℕ) : Prop := ∃ k ∈ W, b = a * k

/-- In any world, if one number that cannot be split divides another, the two are equal. -/
theorem eq_of_dividesIn {W : Set ℕ} {p q : ℕ} (hp : Indecomposable W p) (hq : Indecomposable W q)
    (h : DividesIn W p q) : p = q := by
  obtain ⟨k, hk, rfl⟩ := h
  by_contra hne
  exact hq.2.2 ⟨p, hp.1, k, hk, hp.2.1, fun h1 => hne (by simp [h1]), rfl⟩

/-- `one-factorisation/cannot-be-split`: in `M`, `33` and `77` cannot be split; `25` and `45` can. -/
theorem cannot_be_split :
    -- the options are in this world
    (25 ∈ M ∧ 33 ∈ M ∧ 45 ∈ M ∧ 77 ∈ M) ∧
    -- the key
    ¬ Indecomposable M 25 ∧ Indecomposable M 33 ∧ ¬ Indecomposable M 45 ∧ Indecomposable M 77 ∧
    -- the explanation and the notes
    (25 = 5 * 5 ∧ 45 = 5 * 9 ∧ 5 ∈ M ∧ 9 ∈ M) ∧
    (Nat.divisors 33 = {1, 3, 11, 33} ∧ Nat.divisors 77 = {1, 7, 11, 77}) ∧
    (3 ∉ M ∧ 7 ∉ M ∧ 11 ∉ M) := by
  have h5 : 5 ∈ M := by simp [M]
  have h9 : 9 ∈ M := by simp [M]
  have h11 : 11 ∉ M := by simp [M]
  have d33 : Nat.divisors 33 = {1, 3, 11, 33} := by decide
  have d77 : Nat.divisors 77 = {1, 7, 11, 77} := by decide
  refine ⟨by simp [M], fun h => h.2.2 ⟨5, h5, 5, h5, by norm_num⟩, ?_,
    fun h => h.2.2 ⟨5, h5, 9, h9, by norm_num⟩, ?_, ⟨by norm_num, by norm_num, h5, h9⟩,
    ⟨d33, d77⟩, three_notMem, seven_notMem, h11⟩
  · refine indecomposable_of_divisors (by simp [M]) (by norm_num) fun a ha haM => ?_
    rw [d33] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [.inl rfl, absurd haM three_notMem, absurd haM h11, .inr rfl]
  · refine indecomposable_of_divisors (by simp [M]) (by norm_num) fun a ha haM => ?_
    rw [d77] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [.inl rfl, absurd haM seven_notMem, absurd haM h11, .inr rfl]

/-- In `E`, exactly the numbers that are twice an odd number cannot be split. -/
theorem indecomposable_E_iff {n : ℕ} : Indecomposable E n ↔ ∃ k, n = 2 * (2 * k + 1) := by
  constructor
  · rintro ⟨h, h1, hs⟩
    have h2 := h.resolve_left h1
    by_contra hk
    have h4 : n % 4 = 0 := by
      by_contra h4
      exact hk ⟨n / 4, by omega⟩
    exact hs ⟨2, .inr (by norm_num), n / 2, .inr (by omega), by norm_num, by omega, by omega⟩
  · rintro ⟨k, rfl⟩
    exact E_indecomposable (by omega)

/-- A product of `r` numbers that cannot be split in `E` is `2 ^ r` times an odd number. -/
theorem prod_E (s : Multiset ℕ) (h : ∀ x ∈ s, Indecomposable E x) :
    ∃ k, s.prod = 2 ^ s.card * (2 * k + 1) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨k, hk⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    obtain ⟨l, hl⟩ := indecomposable_E_iff.mp (h a (Multiset.mem_cons_self a s))
    exact ⟨2 * l * k + l + k, by rw [Multiset.prod_cons, Multiset.card_cons, hk, hl]; ring⟩

/-- If `n` is `2 ^ r` times an odd number, every way to write `n` in `E` has `r` parts. -/
theorem card_way {r j n : ℕ} (hn : n = 2 ^ r * (2 * j + 1)) {s : Multiset ℕ} (h : IsWay E n s) :
    s.card = r := by
  obtain ⟨k, hk⟩ := prod_E s h.1
  have e : 2 ^ s.card * (2 * k + 1) = 2 ^ r * (2 * j + 1) := by rw [← hk, h.2, hn]
  have odd : ∀ i : ℕ, ¬ 2 ∣ 2 * i + 1 := fun i => by omega
  have key : ∀ {a b x y : ℕ}, 2 ^ a * (2 * x + 1) = 2 ^ b * (2 * y + 1) → a ≤ b := by
    intro a b x y h
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp
      ((Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr (odd y))).dvd_of_dvd_mul_right
        ⟨2 * x + 1, h.symm⟩)
  exact le_antisymm (key e) (key e.symm)

/-- `one-factorisation/even-world`: in `E` there are one, two and three ways for `12`, `60` and `180`,
and they are the ones that the explanation lists. A number cannot be split exactly if it is twice an
odd number, and a number with exactly two factors `2` always has two parts. -/
theorem even_world :
    -- the key
    ({s | IsWay E 12 s}.ncard = 1 ∧ {s | IsWay E 60 s}.ncard = 2 ∧
      {s | IsWay E 180 s}.ncard = 3) ∧
    -- the ways
    {s | IsWay E 12 s} = {{2, 6}} ∧
    {s | IsWay E 60 s} = {{2, 30}, {6, 10}} ∧
    {s | IsWay E 180 s} = {{2, 90}, {6, 30}, {10, 18}} ∧
    -- the reasons
    (∀ n, Indecomposable E n ↔ ∃ k, n = 2 * (2 * k + 1)) ∧
    (12 = 2 ^ 2 * 3 ∧ 60 = 2 ^ 2 * 15 ∧ 180 = 2 ^ 2 * 45) ∧
    (∀ n j, n = 2 ^ 2 * (2 * j + 1) → ∀ s, IsWay E n s → s.card = 2) := by
  have ind : ∀ k, Indecomposable E (2 * (2 * k + 1)) := fun k => indecomposable_E_iff.mpr ⟨k, rfl⟩
  have pair : ∀ n j, n = 2 ^ 2 * (2 * j + 1) → ∀ s, IsWay E n s →
      ∃ a b, s = {2 * (2 * a + 1), 2 * (2 * b + 1)} ∧ (2 * a + 1) * (2 * b + 1) = 2 * j + 1 := by
    intro n j hn s hs
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp (card_way hn hs)
    obtain ⟨a, rfl⟩ := indecomposable_E_iff.mp (hs.1 x (by simp))
    obtain ⟨b, rfl⟩ := indecomposable_E_iff.mp (hs.1 y (by simp))
    have := hs.2
    rw [Multiset.prod_pair, hn] at this
    exact ⟨a, b, rfl, by linarith⟩
  have w12 : {s | IsWay E 12 s} = {{2, 6}} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨a, b, rfl, e⟩ := pair 12 1 (by norm_num) s h
      have : a ≤ 1 := by nlinarith
      interval_cases a
      · obtain rfl : b = 1 := by omega
        rfl
      · obtain rfl : b = 0 := by omega
        decide
    · rintro rfl
      exact ⟨by simpa using ⟨ind 0, ind 1⟩, by simp⟩
  have w60 : {s | IsWay E 60 s} = {{2, 30}, {6, 10}} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨a, b, rfl, e⟩ := pair 60 7 (by norm_num) s h
      have ha : a ≤ 7 := by nlinarith
      have hb : b ≤ 7 := by nlinarith
      interval_cases a <;> first | omega | (interval_cases b <;> first | omega | decide)
    · rintro (rfl | rfl)
      · exact ⟨by simpa using ⟨ind 0, ind 7⟩, by simp⟩
      · exact ⟨by simpa using ⟨ind 1, ind 2⟩, by simp⟩
  have w180 : {s | IsWay E 180 s} = {{2, 90}, {6, 30}, {10, 18}} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨a, b, rfl, e⟩ := pair 180 22 (by norm_num) s h
      have ha : a ≤ 22 := by nlinarith
      have hb : b ≤ 22 := by nlinarith
      interval_cases a <;> first | omega | (interval_cases b <;> first | omega | decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simpa using ⟨ind 0, ind 22⟩, by simp⟩
      · exact ⟨by simpa using ⟨ind 1, ind 7⟩, by simp⟩
      · exact ⟨by simpa using ⟨ind 2, ind 4⟩, by simp⟩
  refine ⟨⟨?_, ?_, ?_⟩, w12, w60, w180, fun n => indecomposable_E_iff, by norm_num,
    fun n j hn s hs => card_way hn hs⟩
  · rw [w12, Set.ncard_singleton]
  · rw [w60, Set.ncard_pair (by decide)]
  · rw [w180, Set.ncard_eq_three]
    exact ⟨_, _, _, by decide, by decide, by decide, rfl⟩

/-- `one-factorisation/lemma-in-small-world`: the first two lines are right, the third is false, and
the fourth would follow from it. -/
theorem lemma_in_small_world :
    -- the equation, and the first line, with the quotient in this world
    (9 * 49 = 21 * 21 ∧ 21 * 21 = 441 ∧ 49 ∈ M ∧ DividesIn M 9 (21 * 21)) ∧
    -- the second line, and its reason
    (Indecomposable M 9 ∧ Nat.divisors 9 = {1, 3, 9} ∧ 3 ∉ M) ∧
    -- the third line is false, in this world and outside
    (¬ DividesIn M 9 21 ∧ ¬ 9 ∣ 21) ∧
    -- so the step from the first two lines to the third is not valid
    (¬ ∀ p ∈ M, ∀ a ∈ M, ∀ b ∈ M, Indecomposable M p → DividesIn M p (a * b) →
      DividesIn M p a ∨ DividesIn M p b) ∧
    -- the fourth line would follow from the third, and `9 = 21` is absurd
    (Indecomposable M 21 ∧ (DividesIn M 9 21 → 9 = 21) ∧ 9 ≠ 21 ∧
      ∀ p q, Indecomposable M p → Indecomposable M q → DividesIn M p q → p = q) := by
  have h49 : 49 ∈ M := by simp [M]
  have h21 : 21 ∈ M := by simp [M]
  have hd : DividesIn M 9 (21 * 21) := ⟨49, h49, by norm_num⟩
  have hn : ¬ DividesIn M 9 21 := fun ⟨k, _, hk⟩ => by omega
  exact ⟨⟨by norm_num, by norm_num, h49, hd⟩, ⟨nine_indecomposable, divisors_nine, three_notMem⟩,
    ⟨hn, by norm_num⟩,
    fun H => (H 9 nine_indecomposable.1 21 h21 21 h21 nine_indecomposable hd).elim hn hn,
    twentyone_indecomposable, eq_of_dividesIn nine_indecomposable twentyone_indecomposable,
    by norm_num, fun _ _ => eq_of_dividesIn⟩

/-- `one-factorisation/subtract-in-even-world`: the first three lines are right. In the fourth, `2`
divides `2` and `4` in this world but not their sum `6`. The fifth would follow from the fourth. -/
theorem subtract_in_even_world :
    -- the question
    (36 = 2 * 18 ∧ 36 = 6 * 6 ∧ Indecomposable E 2 ∧ Indecomposable E 6 ∧ Indecomposable E 18 ∧
      ∀ a b, Even a → Even b → 0 < b → b < a → a - b ∈ E) ∧
    -- the first line
    (2 * 18 - 2 * 6 = 24 ∧ 6 * 6 - 2 * 6 = 24 ∧ 24 = 2 * 12 ∧ 24 = (6 - 2) * 6) ∧
    -- the second line
    {s | IsWay E 24 s} = {{2, 2, 6}} ∧
    -- the third line
    (6 - 2 = 4 ∧ {s | IsWay E 4 s} = {{2, 2}} ∧ DividesIn E 2 (6 - 2)) ∧
    -- the fourth line: both premisses hold, and the conclusion is false, for the quotient is `3`
    (DividesIn E 2 2 ∧ 2 + (6 - 2) = 6 ∧ ¬ DividesIn E 2 6 ∧ 6 = 2 * (1 + 2) ∧ 3 ∉ E) ∧
    -- the fifth line would follow from the fourth
    ((DividesIn E 2 6 → 2 = 6) ∧ 2 ≠ 6) ∧
    -- in the integers the fourth line is right
    (∀ p x y : ℤ, p * x + p * y = p * (x + y)) ∧ (∀ p a b : ℤ, p ∣ a → p ∣ b → p ∣ a + b) := by
  have i2 : Indecomposable E 2 := E_indecomposable (by norm_num)
  have i6 : Indecomposable E 6 := E_indecomposable (by norm_num)
  have h3 : 3 ∉ E := by simp [E]
  have w4 : {s | IsWay E 4 s} = {{2, 2}} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp (card_way (r := 2) (j := 0) (by norm_num) h)
      obtain ⟨a, rfl⟩ := indecomposable_E_iff.mp (h.1 x (by simp))
      obtain ⟨b, rfl⟩ := indecomposable_E_iff.mp (h.1 y (by simp))
      have e := h.2
      rw [Multiset.prod_pair] at e
      obtain rfl : a = 0 := by nlinarith
      obtain rfl : b = 0 := by omega
      rfl
    · rintro rfl
      exact ⟨by simpa using i2, by simp⟩
  have w24 : {s | IsWay E 24 s} = {{2, 2, 6}} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨x, y, z, rfl⟩ :=
        Multiset.card_eq_three.mp (card_way (r := 3) (j := 1) (by norm_num) h)
      obtain ⟨a, rfl⟩ := indecomposable_E_iff.mp (h.1 x (by simp))
      obtain ⟨b, rfl⟩ := indecomposable_E_iff.mp (h.1 y (by simp))
      obtain ⟨c, rfl⟩ := indecomposable_E_iff.mp (h.1 z (by simp))
      have e : (2 * a + 1) * ((2 * b + 1) * (2 * c + 1)) = 3 := by
        have := h.2
        simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at this
        linarith
      have ha := Nat.le_of_dvd (by norm_num) (Dvd.intro _ e)
      have hb := Nat.le_of_dvd (by norm_num) ((Dvd.intro _ rfl).trans (Dvd.intro_left _ e))
      have hc := Nat.le_of_dvd (by norm_num) ((Dvd.intro_left _ rfl).trans (Dvd.intro_left _ e))
      have ha : a ≤ 1 := by omega
      have hb : b ≤ 1 := by omega
      have hc : c ≤ 1 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide
    · rintro rfl
      exact ⟨by simpa using ⟨i2, i6⟩, by simp⟩
  refine ⟨⟨by norm_num, by norm_num, i2, i6, E_indecomposable (by norm_num), ?_⟩, by norm_num, w24,
    ⟨by norm_num, w4, 2, i2.1, by norm_num⟩,
    ⟨⟨1, .inl rfl, by norm_num⟩, by norm_num, ?_, by norm_num, h3⟩,
    ⟨eq_of_dividesIn i2 i6, by norm_num⟩, fun p x y => by ring, fun p a b => dvd_add⟩
  · rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩ _ _
    exact .inr ⟨by omega, by omega⟩
  · rintro ⟨k, hk, h⟩
    obtain rfl : k = 3 := by omega
    exact h3 hk

/-- `one-factorisation/gcd-by-exponents`: the four numbers for `m = 2 ^ 4 * 3 * 7 ^ 2` and
`n = 2 ^ 2 * 3 ^ 3 * 5`, the greatest common divisor and the least common multiple, the rule for them,
and the list of the divisors of `m`. -/
theorem gcd_by_exponents (m n : ℕ) (hm : m = 2 ^ 4 * 3 * 7 ^ 2) (hn : n = 2 ^ 2 * 3 ^ 3 * 5) :
    -- the key
    (v 2 (Nat.gcd m n) = 2 ∧ v 5 (Nat.gcd m n) = 0 ∧ v 7 (Nat.lcm m n) = 2 ∧
      m.divisors.card = 30) ∧
    -- the explanation
    (Nat.gcd m n = 2 ^ 2 * 3 ∧ Nat.lcm m n = 2 ^ 4 * 3 ^ 3 * 5 * 7 ^ 2) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → ∀ p : ℕ, p.Prime →
      v p (Nat.gcd a b) = min (v p a) (v p b) ∧ v p (Nat.lcm a b) = max (v p a) (v p b)) ∧
    (m.divisors = (Finset.range 5 ×ˢ Finset.range 2 ×ˢ Finset.range 3).image
        (fun e => 2 ^ e.1 * 3 ^ e.2.1 * 7 ^ e.2.2) ∧ 5 * 2 * 3 = 30) := by
  have hg : Nat.gcd m n = 2 ^ 2 * 3 := by subst hm hn; decide
  have hl : Nat.lcm m n = 2 ^ 4 * 3 ^ 3 * 5 * 7 ^ 2 := by subst hm hn; decide
  have hd : m.divisors = (Finset.range 5 ×ˢ Finset.range 2 ×ˢ Finset.range 3).image
      (fun e => 2 ^ e.1 * 3 ^ e.2.1 * 7 ^ e.2.2) := by subst hm; decide +kernel
  refine ⟨⟨?_, ?_, ?_, by rw [hd]; decide +kernel⟩, ⟨hg, hl⟩, fun a b ha hb p hp => ?_, hd,
    by norm_num⟩
  · rw [hg]
    exact v_eq (by norm_num) (n' := 3) (by norm_num) (by norm_num)
  · rw [hg]
    exact v_eq_zero (by norm_num) (by norm_num)
  · rw [hl]
    exact v_eq (by norm_num) (n' := 2 ^ 4 * 3 ^ 3 * 5) (by norm_num) (by norm_num)
  · have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
    have h1 := (gcd_spec ha' hb').2 p hp
    have h2 := (lcm_spec ha' hb').2 p hp
    rw [Int.gcd_natCast_natCast] at h1
    rw [Int.lcm_natCast_natCast] at h2
    exact ⟨h1, h2⟩

/-- `one-factorisation/exponent-of-a-sum`: if `8` and not `16` divides each of the positive integers
`m` and `n`, the exponent of `2` in `m + n` can be `4` and `7`, not `2` and not `3`; it can be exactly
the numbers from `4` on. -/
theorem exponent_of_a_sum :
    let possible : Set ℕ := {e | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (8 ∣ m ∧ ¬ 16 ∣ m) ∧ (8 ∣ n ∧ ¬ 16 ∣ n) ∧
      v 2 ((m + n : ℕ) : ℤ) = e}
    -- the key
    (2 ∉ possible ∧ 3 ∉ possible ∧ 4 ∈ possible ∧ 7 ∈ possible) ∧
    possible = {e | 4 ≤ e} ∧
    -- the exponent of `2` is `3` exactly for such numbers
    (∀ m : ℕ, 0 < m → (v 2 (m : ℤ) = 3 ↔ 8 ∣ m ∧ ¬ 16 ∣ m)) ∧
    -- the explanation
    (∀ m : ℕ, 8 ∣ m ∧ ¬ 16 ∣ m ↔ ∃ a, Odd a ∧ m = 8 * a) ∧
    (∀ a b : ℕ, Odd a → Odd b → Even (a + b) ∧ 8 * a + 8 * b = 8 * (a + b) ∧
      16 ∣ 8 * a + 8 * b) ∧
    (∀ k : ℕ, 1 ≤ k → Odd (2 ^ k - 1) ∧ 8 + 8 * (2 ^ k - 1) = 2 ^ (3 + k) ∧
      v 2 ((8 + 8 * (2 ^ k - 1) : ℕ) : ℤ) = 3 + k) ∧
    -- the prime `3`
    (v 3 1 = 0 ∧ v 3 (1 + 1) = 0) := by
  intro possible
  have form : ∀ m : ℕ, 8 ∣ m ∧ ¬ 16 ∣ m ↔ ∃ a, Odd a ∧ m = 8 * a := fun m =>
    ⟨fun ⟨h1, h2⟩ => ⟨m / 8, Nat.odd_iff.mpr (by omega), by omega⟩,
      fun ⟨a, ⟨k, hk⟩, h⟩ => by omega⟩
  have pow : ∀ k : ℕ, 1 ≤ k → Odd (2 ^ k - 1) ∧ 8 + 8 * (2 ^ k - 1) = 2 ^ (3 + k) ∧
      v 2 ((8 + 8 * (2 ^ k - 1) : ℕ) : ℤ) = 3 + k := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h0 : 0 < 2 ^ j := by positivity
    have e : 8 + 8 * (2 ^ (j + 1) - 1) = 2 ^ (3 + (j + 1)) := by
      rw [pow_add 2 3]
      omega
    refine ⟨⟨2 ^ j - 1, by rw [pow_succ]; omega⟩, e, ?_⟩
    rw [e]
    exact v_eq (by norm_num) (n' := 1) (by push_cast; ring) (by norm_num)
  have all : possible = {e | 4 ≤ e} := by
    ext e
    constructor
    · rintro ⟨m, n, hm, hn, h1, h2, rfl⟩
      exact (v_isGreatest (by norm_num) (by exact_mod_cast (by omega : m + n ≠ 0))).2
        (show ((2 : ℕ) : ℤ) ^ 4 ∣ ((m + n : ℕ) : ℤ) by
          exact_mod_cast (by omega : 2 ^ 4 ∣ m + n))
    · intro (he : 4 ≤ e)
      obtain ⟨h1, -, h3⟩ := pow (e - 3) (by omega)
      have h1' := (form _).mpr ⟨_, h1, rfl⟩
      exact ⟨8, 8 * (2 ^ (e - 3) - 1), by norm_num, by omega, by norm_num, h1', by omega⟩
  refine ⟨by simp [all], all, fun m hm => ?_, form, fun a b ⟨x, hx⟩ ⟨y, hy⟩ => ?_, pow,
    v_one (by norm_num), v_eq_zero (by norm_num) (by norm_num)⟩
  · have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have g := v_isGreatest (p := 2) (by norm_num) hm0
    constructor
    · intro h
      rw [h] at g
      have h1 : ((2 : ℕ) : ℤ) ^ 3 ∣ m := g.1
      refine ⟨by exact_mod_cast h1, fun h16 => ?_⟩
      have : 4 ≤ 3 := g.2 (show ((2 : ℕ) : ℤ) ^ 4 ∣ m by exact_mod_cast h16)
      omega
    · intro h
      obtain ⟨a, ⟨k, hk⟩, rfl⟩ := (form m).mp h
      exact v_eq (by norm_num) (n' := a) (by push_cast; ring) (by omega)
  · exact ⟨⟨x + y + 1, by omega⟩, by ring, by omega⟩

/-- `x` is a fraction of integers. -/
def IsFraction (x : ℝ) : Prop := ∃ a b : ℤ, b ≠ 0 ∧ x = a / b

/-- If the root of a positive rational number `q` is a fraction of integers, all exponents of `q` are
even. -/
theorem even_of_sqrt {q : ℚ} (hq : 0 < q) (h : IsFraction √(q : ℝ)) (p : ℕ) [Fact p.Prime] :
    Even (padicValRat p q) := by
  obtain ⟨a, b, -, h⟩ := h
  have e : q = ((a : ℚ) / b) ^ 2 := by
    have : (q : ℝ) = ((a : ℝ) / b) ^ 2 := by
      rw [← h, Real.sq_sqrt (by exact_mod_cast hq.le)]
    exact_mod_cast this
  have h0 : ((a : ℚ) / b) ≠ 0 := by
    intro h0
    rw [h0] at e
    norm_num at e
    exact hq.ne' e
  rw [e, padicValRat.pow]
  exact ⟨_, by push_cast; ring⟩

/-- `one-factorisation/which-roots`: `√(6 * 10)` and `√(1 + 1/3)` are not fractions of integers. The
other three are `18`, `6` and `3/2`. -/
theorem which_roots :
    -- the key
    IsFraction √(12 * 27) ∧ IsFraction ((4 * 6 * 9 : ℝ) ^ (1 / 3 : ℝ)) ∧ ¬ IsFraction √(6 * 10) ∧
    IsFraction √(2 + 1 / 4) ∧ ¬ IsFraction √(1 + 1 / 3) ∧
    -- the explanation: the three values
    (√(12 * 27) = 18 ∧ (4 * 6 * 9 : ℝ) ^ (1 / 3 : ℝ) = 6 ∧ √(2 + 1 / 4) = 3 / 2) ∧
    -- the products of prime powers
    ((12 * 27 : ℚ) = 2 ^ 2 * 3 ^ 4 ∧ (4 * 6 * 9 : ℚ) = 2 ^ 3 * 3 ^ 3 ∧ (2 + 1 / 4 : ℚ) = 9 / 4 ∧
      (6 * 10 : ℚ) = 2 ^ 2 * 3 * 5 ∧ (1 + 1 / 3 : ℚ) = 2 ^ 2 * 3 ^ (-1 : ℤ)) ∧
    -- the odd exponents at `3`, and why they decide
    (padicValRat 3 (6 * 10) = 1 ∧ padicValRat 3 (1 + 1 / 3) = -1) ∧
    (∀ q : ℚ, 0 < q → IsFraction √(q : ℝ) → ∀ p : ℕ, p.Prime → Even (padicValRat p q)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have r1 : √(12 * 27) = 18 := by
    rw [show (12 * 27 : ℝ) = 18 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have r2 : (4 * 6 * 9 : ℝ) ^ (1 / 3 : ℝ) = 6 := by
    rw [show (4 * 6 * 9 : ℝ) = 6 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have r4 : √(2 + 1 / 4) = 3 / 2 := by
    rw [show (2 + 1 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have n20 : padicValRat 3 (20 : ℚ) = 0 := by
    rw [show (20 : ℚ) = ((20 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num)]
    rfl
  have n4 : padicValRat 3 (4 : ℚ) = 0 := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num)]
    rfl
  have n3 : padicValRat 3 (3 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 3) (by norm_num)
  have e3 : padicValRat 3 (6 * 10) = 1 := by
    rw [show (6 * 10 : ℚ) = 3 * 20 by norm_num, padicValRat.mul (by norm_num) (by norm_num), n3, n20]
    rfl
  have e5 : padicValRat 3 (1 + 1 / 3) = -1 := by
    rw [show (1 + 1 / 3 : ℚ) = 4 / 3 by norm_num, padicValRat.div (by norm_num) (by norm_num), n3, n4]
    rfl
  refine ⟨⟨18, 1, by norm_num, by rw [r1]; norm_num⟩, ⟨6, 1, by norm_num, by rw [r2]; norm_num⟩,
    fun h => ?_, ⟨3, 2, by norm_num, by rw [r4]; norm_num⟩, fun h => ?_, ⟨r1, r2, r4⟩,
    by norm_num, ⟨e3, e5⟩, fun q hq h p hp => ?_⟩
  · have := even_of_sqrt (q := 6 * 10) (by norm_num) (by exact_mod_cast h) 3
    rw [e3] at this
    exact absurd this (by decide)
  · have := even_of_sqrt (q := 1 + 1 / 3) (by norm_num) (by push_cast; exact h) 3
    rw [e5] at this
    exact absurd this (by decide)
  · have := Fact.mk hp
    exact even_of_sqrt hq h p

end Arche.Drills.Items.OneFactorisation
