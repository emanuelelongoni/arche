import Arche.Lessons.First.W9Counting.Divisors
import Arche.Lessons.First.W9Counting.Exactly

/-!
Three sets whose overlaps in pairs do not determine the union, and the primes up to 120 counted by
the rule of inclusion and exclusion.
-/

namespace Arche.Lessons.First.W9Counting.Overlaps

open Finset
open scoped Classical

/-! ### The triangle and the star -/

def triangle : Fin 3 → Finset ℕ := ![{1, 2}, {1, 3}, {2, 3}]

def star : Fin 3 → Finset ℕ := ![{1, 2}, {1, 3}, {1, 4}]

/-- The union of three sets. -/
def union {α : Type*} [DecidableEq α] (A : Fin 3 → Finset α) : Finset α := A 0 ∪ A 1 ∪ A 2

/-- The part common to three sets. -/
def triple {α : Type*} [DecidableEq α] (A : Fin 3 → Finset α) : Finset α := A 0 ∩ A 1 ∩ A 2

/-- The sum of the three sizes. -/
def sizes {α : Type*} (A : Fin 3 → Finset α) : ℕ := #(A 0) + #(A 1) + #(A 2)

/-- The sum of the three overlaps in pairs. -/
def overlaps {α : Type*} [DecidableEq α] (A : Fin 3 → Finset α) : ℕ :=
  #(A 0 ∩ A 1) + #(A 0 ∩ A 2) + #(A 1 ∩ A 2)

section Three

variable {α : Type*} [DecidableEq α] (A : Fin 3 → Finset α)

lemma sub_union (i : Fin 3) : A i ⊆ union A := by
  intro x hx
  fin_cases i <;> simp_all [union]

/-- No element of the union lies in none of the sets. -/
lemma none_outside : Exactly.E (union A) A 0 = 0 := by
  rw [Exactly.E, card_eq_zero, filter_eq_empty_iff]
  intro x hx h
  have none : ∀ i, x ∉ A i := by
    simpa [Exactly.hits, filter_eq_empty_iff] using h
  simp [union, none] at hx

lemma common_one (i : Fin 3) : Exactly.common (union A) A {i} = A i := by
  ext x
  simp only [Exactly.common, mem_filter, mem_singleton, forall_eq]
  exact ⟨fun h => h.2, fun h => ⟨sub_union A i h, h⟩⟩

lemma common_two (i j : Fin 3) : Exactly.common (union A) A {i, j} = A i ∩ A j := by
  ext x
  simp only [Exactly.common, mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    mem_inter]
  exact ⟨fun h => h.2, fun h => ⟨sub_union A i h.1, h⟩⟩

lemma common_three : Exactly.common (union A) A {0, 1, 2} = triple A := by
  ext x
  simp only [Exactly.common, triple, mem_filter, mem_insert, mem_singleton, forall_eq_or_imp,
    forall_eq, mem_inter, and_assoc]
  exact ⟨fun h => h.2, fun h => ⟨sub_union A 0 h.1, h⟩⟩

lemma S_one : Exactly.S (union A) A 1 = sizes A := by
  have : powersetCard 1 (univ : Finset (Fin 3)) = {{0}, {1}, {2}} := by decide
  rw [Exactly.S, this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [common_one, sizes, add_assoc]

lemma S_two : Exactly.S (union A) A 2 = overlaps A := by
  have : powersetCard 2 (univ : Finset (Fin 3)) = {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [Exactly.S, this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [common_two, overlaps, add_assoc]

/-- The rule of inclusion and exclusion for three sets. -/
lemma three_sets : (#(union A) : ℤ) = sizes A - overlaps A + #(triple A) := by
  have key := Counting.Signs.singleElements (union A) univ A
  have left : (union A).filter (Counting.Signs.avoids univ A) = ∅ := by
    rw [filter_eq_empty_iff]
    intro x hx h
    have none : ∀ i, x ∉ A i := fun i => h i (mem_univ i)
    simp [union, none] at hx
  have all : (univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have part (I : Finset (Fin 3)) :
      (union A).filter (Counting.Signs.inside A I) = Exactly.common (union A) A I := by
    ext x
    simp [Exactly.common, Counting.Signs.inside]
  have empty : Exactly.common (union A) A ∅ = union A := by simp [Exactly.common]
  rw [Counting.Signs.formula, left, all] at key
  simp only [part] at key
  repeat rw [sum_insert (by decide)] at key
  rw [sum_singleton] at key
  have c2 : #({0, 1} : Finset (Fin 3)) = 2 ∧ #({0, 2} : Finset (Fin 3)) = 2 ∧
      #({1, 2} : Finset (Fin 3)) = 2 ∧ #({0, 1, 2} : Finset (Fin 3)) = 3 := by decide
  simp only [empty, common_one, common_two, common_three, card_empty, card_singleton, c2.1, c2.2.1,
    c2.2.2.1, c2.2.2.2, Nat.cast_zero] at key
  simp only [sizes, overlaps]
  push_cast
  linarith

/-- The bounds that remain without the triple overlap, from `comb.tally.exactly` (b). -/
lemma bounds : (sizes A : ℤ) - overlaps A ≤ #(union A) ∧ #(union A) ≤ sizes A := by
  obtain ⟨⟨s0, -⟩, -, even, odd⟩ := Exactly.exactly (union A) A
  have h2 := even 2 (by decide)
  have h1 := odd 1 (by decide)
  simp only [sum_range_succ, sum_range_zero, s0, S_one, S_two, none_outside] at h1 h2
  norm_num at h1 h2
  constructor
  · linarith
  · have : (#(union A) : ℤ) ≤ sizes A := by linarith
    exact_mod_cast this

end Three

/-- How often `x` is counted when the sizes are added and the overlaps in pairs subtracted. -/
def counted (A : Fin 3 → Finset ℕ) (x : ℕ) : ℤ :=
  ((if x ∈ A 0 then 1 else 0) + (if x ∈ A 1 then 1 else 0) + (if x ∈ A 2 then 1 else 0)) -
    ((if x ∈ A 0 ∩ A 1 then 1 else 0) + (if x ∈ A 0 ∩ A 2 then 1 else 0) +
      (if x ∈ A 1 ∩ A 2 then 1 else 0))

/-- `comb.tally.false-pairs.witness`. The triangle and the star have the same sizes and the same
overlaps in pairs, and unions with 3 and 4 elements; so those numbers do not determine the union.
An element of all three sets is not counted by the sizes minus the overlaps; the star has one, the
triangle none. With the triple overlap the formula is right, and without it the union still has at
least `6 - 3 = 3` and at most `6` elements. -/
theorem falsePairs :
    ((∀ i, #(triangle i) = 2) ∧ (∀ i j, i < j → #(triangle i ∩ triangle j) = 1) ∧
      #(union triangle) = 3) ∧
    ((∀ i, #(star i) = 2) ∧ (∀ i j, i < j → #(star i ∩ star j) = 1) ∧ #(union star) = 4) ∧
    (¬ ∀ A B : Fin 3 → Finset ℕ, (∀ i, #(A i) = #(B i)) →
      (∀ i j, i < j → #(A i ∩ A j) = #(B i ∩ B j)) → #(union A) = #(union B)) ∧
    (∀ (A : Fin 3 → Finset ℕ) (x : ℕ), x ∈ triple A → counted A x = 0) ∧
    #(triple triangle) = 0 ∧ #(triple star) = 1 ∧
    (∀ A : Fin 3 → Finset ℕ, (#(union A) : ℤ) = sizes A - overlaps A + #(triple A)) ∧
    (∀ A : Fin 3 → Finset ℕ, (∀ i, #(A i) = 2) → (∀ i j, i < j → #(A i ∩ A j) = 1) →
      3 ≤ #(union A) ∧ #(union A) ≤ 6) := by
  have t : (∀ i, #(triangle i) = 2) ∧ (∀ i j, i < j → #(triangle i ∩ triangle j) = 1) ∧
      #(union triangle) = 3 := by decide
  have s : (∀ i, #(star i) = 2) ∧ (∀ i j, i < j → #(star i ∩ star j) = 1) ∧
      #(union star) = 4 := by decide
  refine ⟨t, s, ?_, ?_, by decide, by decide, fun A => three_sets A, ?_⟩
  · intro claim
    have := claim triangle star (fun i => (t.1 i).trans (s.1 i).symm)
      fun i j h => (t.2.1 i j h).trans (s.2.1 i j h).symm
    rw [t.2.2, s.2.2] at this
    exact absurd this (by decide)
  · intro A x hx
    simp only [triple, mem_inter] at hx
    simp [counted, hx.1.1, hx.1.2, hx.2]
  · intro A h1 h2
    have := bounds A
    simp only [sizes, overlaps, h1, h2 0 1 (by decide), h2 0 2 (by decide),
      h2 1 2 (by decide)] at this
    omega

/-! ### The primes up to 120 -/

/-- The four small primes. -/
def small : Finset ℕ := {2, 3, 5, 7}

lemma small_prime {p : ℕ} (hp : p ∈ small) : p.Prime := by
  simp only [small, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

/-- `A_p`: the numbers from `1` to `120` that `p` divides. -/
def multiples (p : ℕ) : Finset ℕ := {k ∈ Icc 1 120 | p ∣ k}

/-- The numbers from `1` to `120` that none of `2, 3, 5, 7` divides. -/
def free : Finset ℕ := {k ∈ Icc 1 120 | ∀ p ∈ small, ¬ p ∣ k}

/-- A number lies in `A_p` for all `p ∈ I` exactly if the product of `I` divides it, and there are
`⌊120/m⌋` such numbers. -/
lemma card_inside {I : Finset ℕ} (hI : I ⊆ small) :
    #((Icc 1 120).filter (Counting.Signs.inside multiples I)) = 120 / ∏ p ∈ I, p := by
  have pos : 0 < ∏ p ∈ I, p := prod_pos fun p hp => (small_prime (hI hp)).pos
  rw [← Divisors.card_multiples 120 pos]
  congr 1
  ext k
  simp only [mem_filter, and_congr_right_iff]
  intro hk
  constructor
  · intro h
    exact prod_primes_dvd k (fun p hp => (small_prime (hI hp)).prime)
      fun p hp => (mem_filter.mp (h p hp)).2
  · intro h p hp
    exact mem_filter.mpr ⟨hk, (dvd_prod_of_mem _ hp).trans h⟩

/-- The terms of the sets `I` of `j` primes together. -/
def level (j : ℕ) : ℕ := ∑ I ∈ powersetCard j small, 120 / ∏ p ∈ I, p

/-- The single primes, the products of two, of three and of four. -/
lemma levels :
    level 0 = 120 ∧ level 1 = 60 + 40 + 24 + 17 ∧ level 2 = 20 + 12 + 8 + 8 + 5 + 3 ∧
      level 3 = 4 + 2 + 1 + 1 ∧ level 4 = 0 := by decide

/-- Step 1. Sixteen terms: `120 - 141 + 56 - 8 + 0 = 27`. -/
lemma card_free : #free = 27 := by
  have key := Counting.Signs.singleElements (Icc 1 120) small multiples
  have left : (Icc 1 120).filter (Counting.Signs.avoids small multiples) = free := by
    ext k
    simp only [free, Counting.Signs.avoids, multiples, mem_filter, and_congr_right_iff]
    intro hk
    simp only [hk, true_and]
  have right : ∑ I ∈ small.powerset, (-1 : ℤ) ^ #I *
      #((Icc 1 120).filter (Counting.Signs.inside multiples I)) =
      ∑ j ∈ range 5, (-1 : ℤ) ^ j * level j := by
    rw [sum_powerset]
    refine sum_congr rfl fun j _ => ?_
    rw [level, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun I hI => ?_
    obtain ⟨sub, card⟩ := mem_powersetCard.mp hI
    rw [card_inside sub, card]
  obtain ⟨l0, l1, l2, l3, l4⟩ := levels
  rw [Counting.Signs.formula, left, right] at key
  simp only [sum_range_succ, sum_range_zero, l0, l1, l2, l3, l4] at key
  norm_num at key
  exact_mod_cast key

/-- Step 2, the reason: a number `k > 1` that is not prime is a product `ab` with `1 < a ≤ b`, and
then `a² ≤ k`. -/
lemma factor {k : ℕ} (hk : 1 < k) (np : ¬ k.Prime) :
    ∃ a b, k = a * b ∧ 1 < a ∧ a ≤ b ∧ a * a ≤ k := by
  obtain ⟨c, ⟨e, rfl⟩, h1, h2⟩ := Nat.exists_dvd_of_not_prime hk np
  have c0 : c ≠ 0 := by rintro rfl; simp at hk
  have e0 : e ≠ 0 := by rintro rfl; simp at hk
  have e1 : e ≠ 1 := by rintro rfl; simp at h2
  rcases le_total c e with h | h
  · exact ⟨c, e, rfl, by omega, h, Nat.mul_le_mul_left c h⟩
  · exact ⟨e, c, mul_comm c e, by omega, h, Nat.mul_le_mul_right e h⟩

/-- Step 2: a number from `2` to `120` that is not prime is divisible by one of `2, 3, 5, 7`. -/
lemma small_factor {k : ℕ} (hk : 1 < k) (top : k ≤ 120) (np : ¬ k.Prime) :
    ∃ p ∈ small, p ∣ k := by
  obtain ⟨a, b, rfl, ha, -, sq⟩ := factor hk np
  have a10 : a ≤ 10 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha.ne'
  have p10 : p ≤ 10 := (Nat.le_of_dvd (by omega) hpa).trans a10
  refine ⟨p, ?_, hpa.trans (dvd_mul_right a b)⟩
  simp only [small, mem_insert, mem_singleton]
  interval_cases p <;> first | omega | exact absurd hp (by norm_num)

/-- Step 2: the numbers left are `1` and the primes from `11` to `120`. -/
lemma free_eq : free = insert 1 {k ∈ Icc 11 120 | k.Prime} := by
  ext k
  simp only [free, mem_filter, mem_insert, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    rcases h1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · have hp : k.Prime := by
        by_contra np
        obtain ⟨p, hp, hpk⟩ := small_factor h1 h2 np
        exact h p hp hpk
      refine Or.inr ⟨⟨?_, h2⟩, hp⟩
      by_contra! low
      have : k ∈ small := by
        simp only [small, mem_insert, mem_singleton]
        interval_cases k <;> first | omega | exact absurd hp (by norm_num)
      exact h k this dvd_rfl
  · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
    · refine ⟨by norm_num, fun p hp h => ?_⟩
      exact (small_prime hp).one_lt.ne' (Nat.dvd_one.mp h)
    · refine ⟨⟨by omega, h2⟩, fun p hp' h => ?_⟩
      have e : p = k := (Nat.prime_dvd_prime_iff_eq (small_prime hp') hp).mp h
      subst e
      simp only [small, mem_insert, mem_singleton] at hp'
      omega

/-- The primes up to `120` are the four small ones and those from `11` on. -/
lemma primes_eq : {k ∈ Icc 1 120 | k.Prime} = small ∪ {k ∈ Icc 11 120 | k.Prime} := by
  ext k
  simp only [mem_filter, mem_union, mem_Icc]
  constructor
  · rintro ⟨⟨-, h2⟩, hp⟩
    by_cases h : 11 ≤ k
    · exact Or.inr ⟨⟨h, h2⟩, hp⟩
    · left
      push Not at h
      simp only [small, mem_insert, mem_singleton]
      interval_cases k <;> first | omega | exact absurd hp (by norm_num)
  · rintro (h | ⟨⟨h1, h2⟩, hp⟩)
    · refine ⟨?_, small_prime h⟩
      simp only [small, mem_insert, mem_singleton] at h
      omega
    · exact ⟨⟨by omega, h2⟩, hp⟩

/-- `x.comb.tally.primes.solution`. (a) Of the numbers from 1 to 120 exactly 27 are divisible by
none of 2, 3, 5, 7. (b) There are 30 primes up to 120; the four primes are enough because a number
`k > 1` that is not prime is `ab` with `1 < a ≤ b` and `a² ≤ k`, so that for `k ≤ 120` one of the
four divides it. -/
theorem primes :
    #{k ∈ Icc 1 120 | ¬ 2 ∣ k ∧ ¬ 3 ∣ k ∧ ¬ 5 ∣ k ∧ ¬ 7 ∣ k} = 27 ∧
    #{k ∈ Icc 1 120 | k.Prime} = 30 ∧
    (∀ k, 1 < k → ¬ k.Prime → ∃ a b, k = a * b ∧ 1 < a ∧ a ≤ b ∧ a * a ≤ k) ∧
    (∀ k, 1 < k → k ≤ 120 → ¬ k.Prime → 2 ∣ k ∨ 3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k) := by
  refine ⟨?_, ?_, fun k => factor, ?_⟩
  · have same : {k ∈ Icc 1 120 | ¬ 2 ∣ k ∧ ¬ 3 ∣ k ∧ ¬ 5 ∣ k ∧ ¬ 7 ∣ k} = free := by
      ext k
      simp [free, small]
    rw [same, card_free]
  · have one : #free = #{k ∈ Icc 11 120 | k.Prime} + 1 := by
      rw [free_eq, card_insert_of_notMem]
      simp
    have apart : Disjoint small {k ∈ Icc 11 120 | k.Prime} := by
      rw [disjoint_left]
      intro k h h'
      have := (mem_Icc.mp (mem_filter.mp h').1).1
      simp only [small, mem_insert, mem_singleton] at h
      omega
    have four : #small = 4 := by decide
    have := card_free
    rw [primes_eq, card_union_of_disjoint apart, four]
    omega
  · intro k h1 h2 np
    obtain ⟨p, hp, h⟩ := small_factor h1 h2 np
    simp only [small, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [h]

end Arche.Lessons.First.W9Counting.Overlaps
