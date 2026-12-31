import Mathlib

namespace Trial

open Monoid Multiplicative

abbrev C4 := Multiplicative (ZMod 4)
abbrev C2 := Multiplicative (ZMod 2)
abbrev G44 := C4 × C4
abbrev G422 := C4 × C2 × C2

lemma card_C4 : Nat.card C4 = 4 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 4)

lemma card_C2 : Nat.card C2 = 2 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

lemma card_G44 : Nat.card G44 = 16 := by
  rw [Nat.card_prod, card_C4]

lemma card_G422 : Nat.card G422 = 16 := by
  rw [Nat.card_prod, Nat.card_prod, card_C4, card_C2, card_C2]

lemma exponent_C4 : exponent C4 = 4 := by
  rw [exponent_multiplicative, ZMod.exponent]

lemma exponent_C2 : exponent C2 = 2 := by
  rw [exponent_multiplicative, ZMod.exponent]

lemma exponent_G44 : exponent G44 = 4 := by
  rw [exponent_prod, exponent_C4]
  simp

lemma exponent_G422 : exponent G422 = 4 := by
  rw [exponent_prod, exponent_prod, exponent_C4, exponent_C2, exponent_C2]
  simp

lemma two_mul_zmod4 (a : ZMod 4) : 2 * a = 0 ↔ a = 0 ∨ a = 2 := by
  fin_cases a <;> decide

lemma pow_two_C4 (x : C4) : x ^ 2 = 1 ↔ x.toAdd = 0 ∨ x.toAdd = 2 := by
  rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, two_mul_zmod4]

lemma card_sq_C4 : Nat.card {x : C4 // x ^ 2 = 1} = 2 := by
  have hne : (1 : C4) ≠ ofAdd 2 := by
    intro h
    have : (0 : ZMod 4) = 2 := by simpa using congrArg toAdd h
    cases this
  have hs : {x : C4 | x ^ 2 = 1} = ({1, ofAdd 2} : Set C4) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [pow_two_C4]
    constructor
    · rintro (h | h)
      · exact Or.inl (toAdd_eq_zero.mp h)
      · exact Or.inr (toAdd.injective (by simp [h]))
    · rintro (rfl | rfl) <;> simp
  change Nat.card ↑{x : C4 | x ^ 2 = 1} = 2
  rw [hs, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  simpa using hne

lemma pow_two_C2 (x : C2) : x ^ 2 = 1 := by
  have h := pow_exponent_eq_one x
  rwa [exponent_C2] at h

lemma card_sq_C2 : Nat.card {x : C2 // x ^ 2 = 1} = 2 :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv pow_two_C2)).trans card_C2

def prodSqEquiv {A B : Type*} [Monoid A] [Monoid B] :
    {x : A × B // x ^ 2 = 1} ≃ {a : A // a ^ 2 = 1} × {b : B // b ^ 2 = 1} where
  toFun := fun ⟨⟨a, b⟩, h⟩ =>
    ⟨⟨a, congrArg Prod.fst (by simpa [pow_two, Prod.mul_def] using h)⟩,
      ⟨b, congrArg Prod.snd (by simpa [pow_two, Prod.mul_def] using h)⟩⟩
  invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
    ⟨(a, b), by simp [pow_two, Prod.mul_def, ha, hb]⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

lemma card_sq_G44 : Nat.card {x : G44 // x ^ 2 = 1} = 4 := by
  rw [Nat.card_congr prodSqEquiv, Nat.card_prod, card_sq_C4, card_sq_C4]

lemma card_sq_C2prod : Nat.card {x : C2 × C2 // x ^ 2 = 1} = 4 := by
  rw [Nat.card_congr prodSqEquiv, Nat.card_prod, card_sq_C2, card_sq_C2]

lemma card_sq_G422 : Nat.card {x : G422 // x ^ 2 = 1} = 8 := by
  rw [Nat.card_congr (prodSqEquiv (A := C4) (B := C2 × C2)), Nat.card_prod, card_sq_C4,
    card_sq_C2prod]

lemma card_sq_preserved {A B : Type*} [Monoid A] [Monoid B] (e : A ≃* B) :
    Nat.card {x : A // x ^ 2 = 1} = Nat.card {x : B // x ^ 2 = 1} :=
  Nat.card_congr
    { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_pow, hx, map_one]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_pow, hy, map_one]⟩
      left_inv := fun ⟨x, _⟩ => by simp
      right_inv := fun ⟨y, _⟩ => by simp }

lemma not_iso : ¬ Nonempty (G44 ≃* G422) := by
  rintro ⟨e⟩
  have h := card_sq_preserved e
  rw [card_sq_G44, card_sq_G422] at h
  cases h

lemma exponent_is_lcm_G44 : exponent G44 = lcm 4 4 := by
  rw [exponent_G44]; simp

lemma exponent_is_lcm_G422 : exponent G422 = lcm 4 (lcm 2 2) := by
  rw [exponent_G422]; simp

lemma lcm_elementary_G44 : lcm (4 : ℕ) 4 = 4 := by simp

lemma lcm_elementary_G422 : lcm (4 : ℕ) (lcm 2 2) = 4 := by simp

/-- Largest part of a partition, via folding `max`. -/
def largest (p : Multiset ℕ) : ℕ := p.fold Nat.max 0

lemma largest_singleton (n : ℕ) : largest {n} = n := by
  simp [largest, Multiset.fold_singleton, Nat.max_eq_left (Nat.zero_le n)]

lemma largest_cons (a : ℕ) (s : Multiset ℕ) : largest (a ::ₘ s) = Nat.max a (largest s) :=
  Multiset.fold_cons_left _ _ _ _

lemma largest_two_ones : largest ({1, 1} : Multiset ℕ) = 1 := by
  simp [largest, Multiset.insert_eq_cons, largest_cons, largest_singleton]

lemma largest_two_one : largest ({2, 1} : Multiset ℕ) = 2 := by
  simp [largest, Multiset.insert_eq_cons, largest_cons, largest_singleton]

lemma largest_three_ones : largest ({1, 1, 1} : Multiset ℕ) = 1 := by
  simp [largest, Multiset.insert_eq_cons, largest_cons, largest_singleton]

lemma sum_eq_zero_of_pos {p : Multiset ℕ} (hpos : ∀ x ∈ p, 1 ≤ x) (hs : p.sum = 0) : p = 0 := by
  by_contra h
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero h
  have hy0 : y = 0 := Nat.eq_zero_of_le_zero ((Multiset.le_sum_of_mem hy).trans_eq hs)
  have : 1 ≤ y := hpos y hy
  omega

lemma partitions_one (p : Multiset ℕ) (hs : p.sum = 1) (hpos : ∀ x ∈ p, 1 ≤ x) :
    p = {1} := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hs
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hp0
  have hx1 : x = 1 :=
    le_antisymm ((Multiset.le_sum_of_mem hx).trans_eq hs) (hpos x hx)
  obtain ⟨p', hp'⟩ := Multiset.exists_cons_of_mem hx
  have hp'sum : p'.sum = 0 := by
    have := congrArg Multiset.sum hp'
    simp [hs, hx1] at this ⊢
    omega
  have hp'0 := sum_eq_zero_of_pos (fun y hy => hpos y (hp' ▸ Multiset.mem_cons_of_mem hy)) hp'sum
  simp [hp', hx1, hp'0]

lemma partitions_two (p : Multiset ℕ) (hs : p.sum = 2) (hpos : ∀ x ∈ p, 1 ≤ x) :
    p = {2} ∨ p = {1, 1} := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hs
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hp0
  have hxle : x ≤ 2 := (Multiset.le_sum_of_mem hx).trans_eq hs
  have hxge : 1 ≤ x := hpos x hx
  interval_cases x
  · obtain ⟨p', hp'⟩ := Multiset.exists_cons_of_mem hx
    have hp'sum : p'.sum = 1 := by
      have := congrArg Multiset.sum hp'
      simp [hs] at this ⊢; omega
    have hp'pos : ∀ y ∈ p', 1 ≤ y := fun y hy => hpos y (hp' ▸ Multiset.mem_cons_of_mem hy)
    have h1 := partitions_one p' hp'sum hp'pos
    refine Or.inr ?_
    rw [hp', h1]
    simp [Multiset.insert_eq_cons]
  · obtain ⟨p', hp'⟩ := Multiset.exists_cons_of_mem hx
    have hp'sum : p'.sum = 0 := by
      have := congrArg Multiset.sum hp'
      simp [hs] at this ⊢; omega
    have hp'0 := sum_eq_zero_of_pos (fun y hy => hpos y (hp' ▸ Multiset.mem_cons_of_mem hy)) hp'sum
    refine Or.inl ?_
    simp [hp', hp'0]

lemma partitions_three (p : Multiset ℕ) (hs : p.sum = 3) (hpos : ∀ x ∈ p, 1 ≤ x) :
    p = {3} ∨ p = {2, 1} ∨ p = {1, 1, 1} := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hs
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hp0
  have hxle : x ≤ 3 := (Multiset.le_sum_of_mem hx).trans_eq hs
  have hxge : 1 ≤ x := hpos x hx
  interval_cases x
  · obtain ⟨p', hp'⟩ := Multiset.exists_cons_of_mem hx
    have hp'sum : p'.sum = 2 := by
      have := congrArg Multiset.sum hp'
      simp [hs] at this ⊢; omega
    have hp'pos : ∀ y ∈ p', 1 ≤ y := fun y hy => hpos y (hp' ▸ Multiset.mem_cons_of_mem hy)
    rcases partitions_two p' hp'sum hp'pos with h | h
    · refine Or.inr (Or.inl ?_)
      rw [hp', h]
      simp [Multiset.insert_eq_cons, Multiset.cons_swap]
    · refine Or.inr (Or.inr ?_)
      rw [hp', h]
      simp [Multiset.insert_eq_cons]
  · obtain ⟨p', hp'⟩ := Multiset.exists_cons_of_mem hx
    have hp'sum : p'.sum = 1 := by
      have := congrArg Multiset.sum hp'
      simp [hs] at this ⊢; omega
    have hp'pos : ∀ y ∈ p', 1 ≤ y := fun y hy => hpos y (hp' ▸ Multiset.mem_cons_of_mem hy)
    have h1 := partitions_one p' hp'sum hp'pos
    refine Or.inr (Or.inl ?_)
    rw [hp', h1]
    simp [Multiset.insert_eq_cons]
  · obtain ⟨p', hp'⟩ := Multiset.exists_cons_of_mem hx
    have hp'sum : p'.sum = 0 := by
      have := congrArg Multiset.sum hp'
      simp [hs] at this ⊢; omega
    have hp'0 := sum_eq_zero_of_pos (fun y hy => hpos y (hp' ▸ Multiset.mem_cons_of_mem hy)) hp'sum
    refine Or.inl ?_
    simp [hp', hp'0]

lemma no_shared_largest_part {n : ℕ} (hn : n ≤ 3) (hn0 : 0 < n)
    (p q : Multiset ℕ) (hp : p.sum = n) (hq : q.sum = n)
    (hp1 : ∀ x ∈ p, 1 ≤ x) (hq1 : ∀ x ∈ q, 1 ≤ x)
    (hmax : largest p = largest q) : p = q := by
  match n, hn0 with
  | 1, _ =>
    rw [partitions_one p (by omega) hp1, partitions_one q (by omega) hq1]
  | 2, _ =>
    rcases partitions_two p (by omega) hp1 with hp' | hp'
      <;> rcases partitions_two q (by omega) hq1 with hq' | hq'
    · rw [hp', hq']
    · rw [hp', hq'] at hmax
      simp [largest_singleton, largest_two_ones] at hmax
    · rw [hp', hq'] at hmax
      simp [largest_singleton, largest_two_ones] at hmax
    · rw [hp', hq']
  | 3, _ =>
    rcases partitions_three p (by omega) hp1 with hp' | hp' | hp'
      <;> rcases partitions_three q (by omega) hq1 with hq' | hq' | hq'
    · rw [hp', hq']
    · rw [hp', hq'] at hmax
      simp [largest_singleton, largest_two_one] at hmax
    · rw [hp', hq'] at hmax
      simp [largest_singleton, largest_three_ones] at hmax
    · rw [hp', hq'] at hmax
      simp [largest_singleton, largest_two_one] at hmax
    · rw [hp', hq']
    · rw [hp', hq'] at hmax
      simp [largest_two_one, largest_three_ones] at hmax
    · rw [hp', hq'] at hmax
      simp [largest_singleton, largest_three_ones] at hmax
    · rw [hp', hq'] at hmax
      simp [largest_two_one, largest_three_ones] at hmax
    · rw [hp', hq']
  | 0, h => cases h.false

lemma smallest_shared_max {n : ℕ} (p q : Multiset ℕ)
    (hp : p.sum = n) (hq : q.sum = n)
    (hp1 : ∀ x ∈ p, 1 ≤ x) (hq1 : ∀ x ∈ q, 1 ≤ x)
    (hne : p ≠ q) (hmax : largest p = largest q) : 4 ≤ n := by
  by_contra h
  have hn : n ≤ 3 := Nat.le_of_not_ge h
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := Nat.eq_zero_of_not_pos h0
    subst this
    exact hne ((sum_eq_zero_of_pos hp1 hp).trans (sum_eq_zero_of_pos hq1 hq).symm)
  exact hne (no_shared_largest_part hn hn0 p q hp hq hp1 hq1 hmax)

lemma two_pow_four : (2 : ℕ) ^ 4 = 16 := by norm_num

def falseClaim : Prop :=
  ∀ (G H : Type) [CommGroup G] [CommGroup H] [Finite G] [Finite H],
    Nat.card G = Nat.card H →
    exponent G = exponent H →
    Nonempty (G ≃* H)

lemma false_claim_fails : ¬ falseClaim := by
  intro h
  exact not_iso (h G44 G422 (card_G44.trans card_G422.symm) (exponent_G44.trans exponent_G422.symm))

theorem main :
    Nat.card G44 = 16 ∧
    Nat.card G422 = 16 ∧
    exponent G44 = 4 ∧
    exponent G422 = 4 ∧
    Nat.card {x : G44 // x ^ 2 = 1} = 4 ∧
    Nat.card {x : G422 // x ^ 2 = 1} = 8 ∧
    ¬ Nonempty (G44 ≃* G422) ∧
    exponent G44 = lcm 4 4 ∧
    exponent G422 = lcm 4 (lcm 2 2) ∧
    lcm (4 : ℕ) 4 = 4 ∧
    lcm (4 : ℕ) (lcm 2 2) = 4 ∧
    (∀ p : Multiset ℕ, p.sum = 1 → (∀ x ∈ p, 1 ≤ x) → p = {1}) ∧
    (∀ p : Multiset ℕ, p.sum = 2 → (∀ x ∈ p, 1 ≤ x) → p = {2} ∨ p = {1, 1}) ∧
    (∀ p : Multiset ℕ, p.sum = 3 → (∀ x ∈ p, 1 ≤ x) →
      p = {3} ∨ p = {2, 1} ∨ p = {1, 1, 1}) ∧
    largest ({2} : Multiset ℕ) ≠ largest ({1, 1} : Multiset ℕ) ∧
    largest ({3} : Multiset ℕ) ≠ largest ({2, 1} : Multiset ℕ) ∧
    largest ({3} : Multiset ℕ) ≠ largest ({1, 1, 1} : Multiset ℕ) ∧
    largest ({2, 1} : Multiset ℕ) ≠ largest ({1, 1, 1} : Multiset ℕ) ∧
    (∀ (n : ℕ) (p q : Multiset ℕ),
      p.sum = n → q.sum = n → (∀ x ∈ p, 1 ≤ x) → (∀ x ∈ q, 1 ≤ x) →
      p ≠ q → largest p = largest q → 4 ≤ n) ∧
    (2 : ℕ) ^ 4 = 16 ∧
    ¬ falseClaim :=
  ⟨card_G44, card_G422, exponent_G44, exponent_G422, card_sq_G44, card_sq_G422, not_iso,
    exponent_is_lcm_G44, exponent_is_lcm_G422, lcm_elementary_G44, lcm_elementary_G422,
    partitions_one, partitions_two, partitions_three,
    by rw [largest_singleton, largest_two_ones]; decide,
    by rw [largest_singleton, largest_two_one]; decide,
    by rw [largest_singleton, largest_three_ones]; decide,
    by rw [largest_two_one, largest_three_ones]; decide,
    fun n p q => smallest_shared_max p q, two_pow_four, false_claim_fails⟩

end Trial
