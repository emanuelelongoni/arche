import Arche.Lessons.Next.N1Factoring.Unity
import Mathlib.Tactic

/-! `x.ring.factoring.one-piece`: when `1 + X + ⋯ + X ^ (l - 1)` is irreducible modulo `p`. -/

namespace Arche.Lessons.Next.N1Factoring.OnePiece

open Polynomial Arche.Lessons.Next.N1Factoring.Count

/-- `S_l = 1 + X + ⋯ + X ^ (l - 1)` modulo `p`. -/
noncomputable def S (p l : ℕ) : (ZMod p)[X] := ∑ i ∈ Finset.range l, X ^ i

section Step1

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]

omit [Fact l.Prime] in
theorem split_off : (X ^ l - 1 : (ZMod p)[X]) = (X - 1) * S p l := (mul_geom_sum X l).symm

theorem coprime (h : l ≠ p) : (Fintype.card (ZMod p)).Coprime l := by
  rw [ZMod.card]; exact (Nat.coprime_primes Fact.out Fact.out).mpr h.symm

theorem S_noSquare (h : l ≠ p) : NoSquare (S p l) := fun g hg hd =>
  Unity.noSquare (coprime h) g hg (hd.trans ⟨X - 1, by rw [split_off]; ring⟩)

/-- The irreducible factors of `S_l` are those of `X ^ l - 1` that divide no `X ^ e - 1` with
`0 < e < l`: only `X - 1` belongs to the orbit `{0}`. -/
theorem factors_S (h : l ≠ p) : factors (S p l) =
    {g ∈ factors (X ^ l - 1 : (ZMod p)[X]) | g ∣ X ^ l - 1 ∧
      ∀ e, 0 < e → e < l → ¬ g ∣ X ^ e - 1} := by
  have hl : l.Prime := Fact.out
  have hX : (X - 1 : (ZMod p)[X]) = X - C 1 := by simp
  ext g
  constructor
  · rintro ⟨gm, gi, gd⟩
    have hd : g ∣ X ^ l - 1 := by rw [split_off]; exact gd.mul_left _
    refine ⟨⟨gm, gi, hd⟩, ((Unity.least_iff hd l).1 ?_).2⟩
    refine (hl.eq_one_or_self_of_dvd _ (Unity.least_dvd hd)).resolve_left fun h1 => ?_
    -- otherwise `g` divides `X - 1`, and `g ^ 2` divides `X ^ l - 1`
    have hg1 := ((Unity.least_iff hd 1).1 h1).2.1
    rw [pow_one] at hg1
    refine Unity.noSquare (coprime (p := p) h) g gi.natDegree_pos ?_
    rw [split_off, sq]
    exact mul_dvd_mul hg1 gd
  · rintro ⟨⟨gm, gi, gd⟩, -, hle⟩
    refine ⟨gm, gi, ?_⟩
    rw [split_off] at gd
    exact (gi.prime.dvd_or_dvd gd).resolve_left fun hd =>
      hle 1 one_pos hl.one_lt (by rwa [pow_one])

theorem ord_eq (h : l ≠ p) : Unity.ord l (Fintype.card (ZMod p)) = orderOf (p : ZMod l) := by
  rw [Unity.ord_eq Fintype.card_pos (coprime h), ZMod.card]

/-- Step 1: `S_l` has `(l - 1) / o` irreducible factors, with `o` the order of `p` modulo `l`. -/
theorem S_count (h : l ≠ p) : (factors (S p l)).ncard = (l - 1) / orderOf (p : ZMod l) := by
  have hb := ((Unity.rootsOfUnity.1 (ZMod p) l (coprime h)).2.2.2 l
    (Nat.mem_divisors_self l (NeZero.ne l))).1
  rw [factors_S h, hb, Nat.totient_prime Fact.out, ord_eq h]

/-- Step 1: all irreducible factors of `S_l` have the degree `o`. -/
theorem S_degrees (h : l ≠ p) {g : (ZMod p)[X]} (hg : g ∈ factors (S p l)) :
    g.natDegree = orderOf (p : ZMod l) := by
  rw [factors_S h] at hg
  rw [((Unity.rootsOfUnity.1 (ZMod p) l (coprime h)).2.2.2 l
    (Nat.mem_divisors_self l (NeZero.ne l))).2 g hg.1 hg.2.1 hg.2.2, ord_eq h]

theorem order_dvd (h : l ≠ p) : orderOf (p : ZMod l) ∣ l - 1 := by
  have := ((Unity.rootsOfUnity.1 (ZMod p) l (coprime h)).1 l
    (Nat.mem_divisors_self l (NeZero.ne l))).2
  rwa [ord_eq h, Nat.totient_prime Fact.out] at this

theorem irreducible_iff_order (h : l ≠ p) :
    Irreducible (S p l) ↔ orderOf (p : ZMod l) = l - 1 := by
  have h0 : S p l ≠ 0 := fun e =>
    (Unity.monic (F := ZMod p) (n := l)).ne_zero (by rw [split_off, e, mul_zero])
  rw [irreducible_iff h0 (S_noSquare h), S_count h]
  have hl : l.Prime := Fact.out
  have h2 := hl.two_le
  obtain ⟨k, hk⟩ := order_dvd h
  have hpos : 0 < orderOf (p : ZMod l) := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_mul] at hk; omega
  rw [Nat.div_eq_iff_eq_mul_left hpos (order_dvd h), one_mul, eq_comm]

/-- The order is `l - 1` exactly if the powers of `p` are all the remainders other than `0`. -/
theorem order_iff (h : l ≠ p) :
    orderOf (p : ZMod l) = l - 1 ↔ ∀ r : ZMod l, r ≠ 0 → ∃ k : ℕ, (p : ZMod l) ^ k = r := by
  have hl : l.Prime := Fact.out
  have h2 := hl.two_le
  have hp0 : (p : ZMod l) ≠ 0 := fun e =>
    h ((Nat.prime_dvd_prime_iff_eq hl Fact.out).mp ((ZMod.natCast_eq_zero_iff p l).mp e))
  have hpos : 0 < orderOf (p : ZMod l) := Nat.pos_of_ne_zero fun e => by
    have := order_dvd h
    rw [e, zero_dvd_iff] at this; omega
  let P := (Finset.range (orderOf (p : ZMod l))).image fun k => (p : ZMod l) ^ k
  have hP : P.card = orderOf (p : ZMod l) := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb hab =>
      pow_injOn_Iio_orderOf (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hsub : P ⊆ Finset.univ.erase 0 := by
    intro r hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_erase.mpr ⟨pow_ne_zero k hp0, Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase (0 : ZMod l)).card = l - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  constructor
  · intro ho r hr
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hP, ho])
    have : r ∈ P := by rw [heq]; exact Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp this
    exact ⟨k, hk⟩
  · intro hall
    have hle : Finset.univ.erase 0 ⊆ P := by
      intro r hr
      obtain ⟨k, hk⟩ := hall r (Finset.mem_erase.mp hr).1
      exact Finset.mem_image.mpr ⟨k % _, Finset.mem_range.mpr (Nat.mod_lt _ hpos), by
        rw [pow_mod_orderOf, hk]⟩
    rw [← hP, ← hcard, Finset.Subset.antisymm hsub hle]

end Step1

/-- Step 2: the order of `2` modulo the odd primes below `20`. -/
theorem orders : orderOf ((2 : ℕ) : ZMod 3) = 2 ∧ orderOf ((2 : ℕ) : ZMod 5) = 4 ∧
    orderOf ((2 : ℕ) : ZMod 7) = 3 ∧ orderOf ((2 : ℕ) : ZMod 11) = 10 ∧
    orderOf ((2 : ℕ) : ZMod 13) = 12 ∧ orderOf ((2 : ℕ) : ZMod 17) = 8 ∧
    orderOf ((2 : ℕ) : ZMod 19) = 18 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [orderOf_eq_iff (by decide)] <;> decide

theorem below_twenty (l : ℕ) (hl : l.Prime) (h2 : l ≠ 2) (h20 : l < 20) :
    Irreducible (S 2 l) ↔ l ∈ ({3, 5, 11, 13, 19} : Finset ℕ) := by
  have : Fact l.Prime := ⟨hl⟩
  rw [irreducible_iff_order h2]
  obtain ⟨h3, h5, h7, h11, h13, h17, h19⟩ := orders
  have hcases : l = 3 ∨ l = 5 ∨ l = 7 ∨ l = 11 ∨ l = 13 ∨ l = 17 ∨ l = 19 := by
    clear this
    interval_cases l <;> first | omega | (exfalso; revert hl; decide)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h3]; decide
  · rw [h5]; decide
  · rw [h7]; decide
  · rw [h11]; decide
  · rw [h13]; decide
  · rw [h17]; decide
  · rw [h19]; decide

section TwentyThree

instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `2 ^ 11 = 89 · 23 + 1`, so the order divides `11`, and it is not `1`. -/
theorem order_23 : orderOf ((2 : ℕ) : ZMod 23) = 11 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ (by decide)
  rw [← Nat.cast_pow, show 2 ^ 11 = 89 * 23 + 1 by norm_num, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one]

end TwentyThree

/-- `x.ring.factoring.one-piece.solution`: (a) for different primes `l` and `p`, `S_l` is
irreducible modulo `p` exactly if the powers of `p` give all remainders modulo `l` other than `0`;
(b) for the odd primes `l < 20`, `S_l` is irreducible modulo `2` exactly for `3, 5, 11, 13, 19`;
(c) modulo `2`, `S₂₃` has two irreducible factors, it is not divisible by a square, and both
factors have degree `11`. -/
theorem onePiece :
    (∀ p l : ℕ, p.Prime → l.Prime → l ≠ p →
      (Irreducible (S p l) ↔ ∀ r : ZMod l, r ≠ 0 → ∃ k : ℕ, (p : ZMod l) ^ k = r)) ∧
    (∀ l : ℕ, l.Prime → l ≠ 2 → l < 20 →
      (Irreducible (S 2 l) ↔ l ∈ ({3, 5, 11, 13, 19} : Finset ℕ))) ∧
    (factors (S 2 23)).ncard = 2 ∧ NoSquare (S 2 23) ∧
    ∀ g ∈ factors (S 2 23), g.natDegree = 11 := by
  refine ⟨fun p l hp hl h => ?_, below_twenty, ?_, S_noSquare (by decide), fun g hg => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact l.Prime := ⟨hl⟩
    exact (irreducible_iff_order h).trans (order_iff h)
  · rw [S_count (by decide), order_23]
  · rw [S_degrees (by decide) hg, order_23]

end Arche.Lessons.Next.N1Factoring.OnePiece
