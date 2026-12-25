import Arche.Lessons.Next.N1Factoring.Unity
import Mathlib.FieldTheory.Finiteness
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

theorem S_ne_zero : S p l ≠ 0 := by
  intro h
  have := split_off (p := p) (l := l)
  rw [h, mul_zero] at this
  exact Unity.monic.ne_zero this

theorem S_degree : (S p l).natDegree + 1 = l := by
  have h := congrArg natDegree (split_off (p := p) (l := l))
  rw [Unity.degree, natDegree_mul (by simpa using X_sub_C_ne_zero (1 : ZMod p)) S_ne_zero,
    show (X - 1 : (ZMod p)[X]) = X - C 1 by simp, natDegree_X_sub_C] at h
  omega

theorem coprime (h : l ≠ p) : (Fintype.card (ZMod p)).Coprime l := by
  rw [ZMod.card]; exact (Nat.coprime_primes Fact.out Fact.out).mpr h.symm

theorem S_noSquare (h : l ≠ p) : NoSquare (S p l) := fun g hg hd =>
  Unity.noSquare (coprime h) g hg (hd.trans ⟨X - 1, by rw [split_off]; ring⟩)

/-- The irreducible factors of `X ^ l - 1` are `X - 1` and those of `S_l`. -/
theorem factors_split (h : l ≠ p) :
    (factors (X ^ l - 1 : (ZMod p)[X])).ncard = (factors (S p l)).ncard + 1 := by
  have hX : (X - 1 : (ZMod p)[X]) = X - C 1 := by simp
  have hm : (X - 1 : (ZMod p)[X]).Monic := hX ▸ monic_X_sub_C 1
  have hi : Irreducible (X - 1 : (ZMod p)[X]) := hX ▸ irreducible_X_sub_C 1
  have hins : factors (X ^ l - 1 : (ZMod p)[X]) = insert (X - 1) (factors (S p l)) := by
    ext g
    constructor
    · rintro ⟨gm, gi, gd⟩
      rw [split_off] at gd
      rcases gi.prime.dvd_or_dvd gd with hd | hd
      · exact .inl (eq_of_monic_of_associated gm hm (gi.associated_of_dvd hi hd))
      · exact .inr ⟨gm, gi, hd⟩
    · rintro (rfl | ⟨gm, gi, gd⟩)
      · exact ⟨hm, hi, by rw [split_off]; exact dvd_mul_right _ _⟩
      · exact ⟨gm, gi, by rw [split_off]; exact gd.mul_left _⟩
  have hnot : (X - 1 : (ZMod p)[X]) ∉ factors (S p l) := by
    rintro ⟨-, -, hd⟩
    refine Unity.noSquare (coprime (p := p) h) (X - 1) (by rw [hX, natDegree_X_sub_C]; omega) ?_
    rw [split_off, sq]
    exact mul_dvd_mul_left _ hd
  have hfin : (factors (S p l)).Finite := by
    classical
    rw [← factors_coe S_ne_zero]; exact Finset.finite_toSet _
  rw [hins, Set.ncard_insert_of_notMem hnot hfin]

theorem order_dvd (h : l ≠ p) : orderOf (p : ZMod l) ∣ l - 1 := by
  have := (Unity.rootsOfUnity.1 (ZMod p) l (coprime h)).2.2.2.1 l
    (Nat.mem_divisors_self l (NeZero.ne l))
  rwa [ZMod.card, Nat.totient_prime Fact.out] at this

/-- Step 1: beside the orbit `{0}` there are `(l - 1) / o` orbits, with `o` the order of `p`. -/
theorem S_count (h : l ≠ p) : (factors (S p l)).ncard = (l - 1) / orderOf (p : ZMod l) := by
  obtain ⟨-, h1, h2, -, h3⟩ := Unity.rootsOfUnity.1 (ZMod p) l (coprime h)
  have hl : l.Prime := Fact.out
  rw [factors_split h, h2, hl.divisors, Finset.sum_pair hl.one_lt.ne, h3, Nat.totient_one,
    Nat.totient_prime hl, ZMod.card] at h1
  omega

theorem irreducible_iff_order (h : l ≠ p) :
    Irreducible (S p l) ↔ orderOf (p : ZMod l) = l - 1 := by
  rw [irreducible_iff S_ne_zero (S_noSquare h), S_count h]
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

section Step3

instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `2 ^ 11 = 89 · 23 + 1`, and `11` is prime. -/
theorem order_23 : orderOf ((2 : ℕ) : ZMod 23) = 11 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ (by decide)
  rw [← Nat.cast_pow, show 2 ^ 11 = 89 * 23 + 1 by norm_num, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, mul_zero, zero_add, Nat.cast_one]

theorem two_factors : (factors (S 2 23)).ncard = 2 := by
  rw [S_count (by decide), order_23]

/-- The degree of an irreducible factor of `S₂₃` is a multiple of `11`. -/
theorem eleven_dvd {g : (ZMod 2)[X]} (hg : g ∈ factors (S 2 23)) : 11 ∣ g.natDegree := by
  obtain ⟨-, hi, hd⟩ := hg
  have : Fact (Irreducible g) := ⟨hi⟩
  let P := AdjoinRoot.powerBasis hi.ne_zero
  have : Module.Finite (ZMod 2) (AdjoinRoot g) := P.finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod 2)
  let := Fintype.ofFinite (AdjoinRoot g)
  -- the field `E` has `2 ^ e` elements
  have hcard : Fintype.card (AdjoinRoot g) = 2 ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, P.finrank, AdjoinRoot.powerBasis_dim]
  let x := AdjoinRoot.root g
  have hS : ∑ i ∈ Finset.range 23, x ^ i = 0 := by
    have := AdjoinRoot.mk_eq_zero.mpr hd
    rwa [S, map_sum, Finset.sum_congr rfl fun i _ => by rw [map_pow, AdjoinRoot.mk_X]] at this
  have hx : x ^ 23 = 1 := by
    have := mul_geom_sum x 23
    rw [hS, mul_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hx1 : x ≠ 1 := by
    intro e
    rw [e] at hS
    have h23 : AdjoinRoot.of g (23 : ZMod 2) = 0 := by
      rw [map_ofNat]; simpa using hS
    exact absurd ((map_eq_zero _).mp h23) (by decide)
  have hx0 : x ≠ 0 := by
    intro e
    rw [e] at hx
    simp at hx
  have ho : 23 ∣ 2 ^ g.natDegree - 1 := by
    rw [← orderOf_eq_prime hx hx1, ← hcard]
    exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)
  rw [← order_23]
  refine orderOf_dvd_of_pow_eq_one ?_
  have := (ZMod.natCast_eq_zero_iff _ 23).mpr ho
  rwa [Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero, Nat.cast_pow, Nat.cast_one] at this

theorem degrees {g : (ZMod 2)[X]} (hg : g ∈ factors (S 2 23)) : g.natDegree = 11 := by
  obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.mp two_factors
  have ha : a ∈ factors (S 2 23) := by rw [he]; exact .inl rfl
  have hb : b ∈ factors (S 2 23) := by rw [he]; exact .inr rfl
  have hsum : a.natDegree + b.natDegree = 22 := by
    have hprod := prod_factors (S_ne_zero (p := 2) (l := 23)) (S_noSquare (by decide))
    have hset : (UniqueFactorizationMonoid.normalizedFactors (S 2 23)).toFinset = {a, b} :=
      Finset.coe_injective (by rw [factors_coe S_ne_zero, he]; simp)
    rw [hset, Finset.prod_pair hab] at hprod
    have := congrArg natDegree hprod
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr S_ne_zero),
      natDegree_mul ha.1.ne_zero hb.1.ne_zero] at this
    have := S_degree (p := 2) (l := 23)
    omega
  have pa := ha.2.1.natDegree_pos
  have pb := hb.2.1.natDegree_pos
  have da := eleven_dvd ha
  have db := eleven_dvd hb
  rw [he] at hg
  rcases hg with rfl | rfl <;> omega

end Step3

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
  refine ⟨fun p l hp hl h => ?_, below_twenty, two_factors, S_noSquare (by decide),
    fun g hg => degrees hg⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact l.Prime := ⟨hl⟩
  exact (irreducible_iff_order h).trans (order_iff h)

end Arche.Lessons.Next.N1Factoring.OnePiece
