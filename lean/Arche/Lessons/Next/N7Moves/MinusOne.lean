import Arche.Lessons.Next.N7Moves.Pairs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Next.N7Moves.MinusOne
open Finset

variable (p : ℕ) [hp : Fact p.Prime]

/-- The sets `{x, -x}` of nonzero remainders modulo `p`. -/
def sets : Finset (Finset (ZMod p)) := (univ.erase 0).image fun x => {x, -x}

/-- The map of the inverses, applied to a set. -/
def inverses (B : Finset (ZMod p)) : Finset (ZMod p) := B.image (·⁻¹)

variable {p}

lemma mem_sets {B : Finset (ZMod p)} : B ∈ sets p ↔ ∃ x, x ≠ 0 ∧ {x, -x} = B := by
  simp [sets]

/-- The number `2` is not zero, because `p` is odd. -/
lemma two_ne (odd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

/-- If `x = -x`, then `2x = 0` and `x = 0`. -/
lemma ne_neg (odd : p ≠ 2) {x : ZMod p} (hx : x ≠ 0) : x ≠ -x := by
  intro h
  have : 2 * x = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).elim (two_ne odd) hx

/-- Step 1. Each set has two elements, and there are `p - 1` nonzero remainders. -/
lemma count (odd : p ≠ 2) : #(sets p) = (p - 1) / 2 := by
  have cover : (sets p).biUnion id = univ.erase 0 := by
    ext z
    simp only [mem_biUnion, mem_sets, id, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [mem_singleton.mp hz]; exact neg_ne_zero.mpr hx
    · exact fun hz => ⟨_, ⟨z, hz, rfl⟩, mem_insert_self _ _⟩
  have dis : (sets p : Set (Finset (ZMod p))).PairwiseDisjoint id := by
    refine (Pairs.disjoint_pairs (τ := fun x : ZMod p => -x) neg_neg).subset ?_
    intro B hB
    obtain ⟨x, -, rfl⟩ := mem_sets.mp (mem_coe.mp hB)
    exact mem_coe.mpr (mem_image_of_mem _ (mem_univ x))
  have total : #(univ.erase (0 : ZMod p)) = #(sets p) * 2 := by
    rw [← cover, card_biUnion dis]
    refine sum_const_nat fun B hB => ?_
    obtain ⟨x, hx, rfl⟩ := mem_sets.mp hB
    exact card_pair (ne_neg odd hx)
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at total
  omega

/-- The map sends `{x, -x}` to `{x⁻¹, -x⁻¹}`. -/
lemma inverses_pair (x : ZMod p) : inverses p {x, -x} = {x⁻¹, -x⁻¹} := by
  rw [inverses, image_insert, image_singleton, inv_neg]

lemma inverses_mem {B : Finset (ZMod p)} (h : B ∈ sets p) : inverses p B ∈ sets p := by
  obtain ⟨x, hx, rfl⟩ := mem_sets.mp h
  exact mem_sets.mpr ⟨x⁻¹, inv_ne_zero hx, (inverses_pair x).symm⟩

lemma inverses_twice (B : Finset (ZMod p)) : inverses p (inverses p B) = B := by
  rw [inverses, inverses, image_image]
  simp

/-- Two of the sets are equal if and only if `x = y` or `x = -y`. -/
lemma pair_eq_iff {x y : ZMod p} : ({x, -x} : Finset (ZMod p)) = {y, -y} ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have : x ∈ ({x, -x} : Finset (ZMod p)) := mem_insert_self _ _
    simpa [h] using this
  · rintro (rfl | rfl)
    · rfl
    · rw [neg_neg, pair_comm]

/-- Step 2. A set stays if and only if `x ^ 2 = 1` or `x ^ 2 = -1`. -/
lemma stays_iff {x : ZMod p} (hx : x ≠ 0) :
    inverses p {x, -x} = {x, -x} ↔ x ^ 2 = 1 ∨ x ^ 2 = -1 := by
  rw [inverses_pair, pair_eq_iff]
  refine or_congr ?_ ?_
  · rw [inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ hx, sq]
  · rw [inv_eq_iff_eq_inv, inv_neg, eq_neg_iff_add_eq_zero]
    constructor <;> intro h
    · field_simp at h; linear_combination h
    · field_simp; linear_combination h

/-- Step 2. From `x ^ 2 = c ^ 2` follows `(x - c)(x + c) = 0`, and so `x = c` or `x = -c`. -/
lemma roots {x c : ZMod p} (h : x ^ 2 = c ^ 2) : x = c ∨ x = -c := by
  have : (x - c) * (x + c) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (eq_neg_of_add_eq_zero_left h)

/-- Step 2. The set `{1, -1}` stays, and no other one with `x ^ 2 = 1`. -/
lemma stay_without (no : ¬ ∃ i : ZMod p, i ^ 2 = -1) :
    {B ∈ sets p | inverses p B = B} = {{1, -1}} := by
  ext B
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hB, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_sets.mp hB
    rcases (stays_iff hx).mp h with h | h
    · exact pair_eq_iff.mpr (roots (by rw [h, one_pow]))
    · exact (no ⟨x, h⟩).elim
  · rintro rfl
    exact ⟨mem_sets.mpr ⟨1, one_ne_zero, rfl⟩, (stays_iff one_ne_zero).mpr (.inl (one_pow 2))⟩

lemma ne_zero_of_sq {i : ZMod p} (hi : i ^ 2 = -1) : i ≠ 0 := by
  rintro rfl
  rw [zero_pow two_ne_zero, eq_comm, neg_eq_zero] at hi
  exact one_ne_zero hi

/-- Step 2. If `i ^ 2 = -1`, then `{1, -1}` and `{i, -i}` stay, and no other one. -/
lemma stay_with {i : ZMod p} (hi : i ^ 2 = -1) :
    {B ∈ sets p | inverses p B = B} = {{1, -1}, {i, -i}} := by
  have i0 := ne_zero_of_sq hi
  ext B
  rw [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hB, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_sets.mp hB
    rcases (stays_iff hx).mp h with h | h
    · exact .inl (pair_eq_iff.mpr (roots (by rw [h, one_pow])))
    · exact .inr (pair_eq_iff.mpr (roots (by rw [h, hi])))
  · rintro (rfl | rfl)
    · exact ⟨mem_sets.mpr ⟨1, one_ne_zero, rfl⟩, (stays_iff one_ne_zero).mpr (.inl (one_pow 2))⟩
    · exact ⟨mem_sets.mpr ⟨i, i0, rfl⟩, (stays_iff i0).mpr (.inr hi)⟩

/-- Step 2. The two sets are different, since `1 ≠ -1`. -/
lemma different (odd : p ≠ 2) {i : ZMod p} (hi : i ^ 2 = -1) :
    ({1, -1} : Finset (ZMod p)) ≠ {i, -i} := by
  intro h
  apply ne_neg odd (one_ne_zero (α := ZMod p))
  rcases pair_eq_iff.mp h with h | h
  · rw [← hi, ← h, one_pow]
  · rw [← hi, ← neg_sq, ← h, one_pow]

/-- Step 3. The number `-1` is a square if and only if `(p - 1) / 2` is even. -/
lemma square_iff (odd : p ≠ 2) : (∃ i : ZMod p, i ^ 2 = -1) ↔ Even ((p - 1) / 2) := by
  rw [← count odd,
    Pairs.even_on (sets p) (inverses p) (fun _ => inverses_mem) fun B _ => inverses_twice B]
  constructor
  · rintro ⟨i, hi⟩
    rw [stay_with hi, card_pair (different odd hi)]
    decide
  · intro even
    by_contra no
    rw [stay_without no, card_singleton] at even
    exact absurd even (by decide)

/-- x.comb.moves.minus-one.solution. Parts (a), (b) and (c) for an odd prime number `p`. -/
theorem minusOne (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) :
    -- (a)
    #(sets p) = (p - 1) / 2 ∧
    -- (b)
    ((∀ x : ZMod p, inverses p {x, -x} = {x⁻¹, -x⁻¹}) ∧
      (∀ B ∈ sets p, inverses p B ∈ sets p ∧ inverses p (inverses p B) = B) ∧
      ((¬ ∃ i : ZMod p, i ^ 2 = -1) → {B ∈ sets p | inverses p B = B} = {{1, -1}}) ∧
      (∀ i : ZMod p, i ^ 2 = -1 → {B ∈ sets p | inverses p B = B} = {{1, -1}, {i, -i}} ∧
        ({1, -1} : Finset (ZMod p)) ≠ {i, -i})) ∧
    -- (c)
    ((∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD p]) ↔ p ≡ 1 [MOD 4]) := by
  refine ⟨count odd, ⟨inverses_pair, fun B hB => ⟨inverses_mem hB, inverses_twice B⟩,
    stay_without, fun i hi => ⟨stay_with hi, different odd hi⟩⟩, ?_⟩
  have lift : (∃ x : ℤ, x ^ 2 ≡ -1 [ZMOD p]) ↔ ∃ i : ZMod p, i ^ 2 = -1 := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ p).mpr hx⟩
    · rintro ⟨i, hi⟩
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective i
      exact ⟨x, (ZMod.intCast_eq_intCast_iff _ _ p).mp (by exact_mod_cast hi)⟩
  rw [lift, square_iff odd]
  have o := (Fact.out : p.Prime).eq_two_or_odd.resolve_left odd
  rw [Nat.even_iff, Nat.ModEq]
  omega

end Arche.Lessons.Next.N7Moves.MinusOne
