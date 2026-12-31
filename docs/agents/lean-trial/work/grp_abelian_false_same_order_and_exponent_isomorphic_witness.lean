import Mathlib

namespace Trial

open Monoid Multiplicative

abbrev C4 := Multiplicative (ZMod 4)
abbrev C2 := Multiplicative (ZMod 2)
abbrev G44 := C4 × C4
abbrev G422 := C4 × C2 × C2

lemma card_C4 : Nat.card C4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_G44 : Nat.card G44 = 16 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_G422 : Nat.card G422 = 16 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma exponent_C4 : exponent C4 = 4 := by
  rw [exponent_multiplicative, ZMod.exponent]

lemma exponent_C2 : exponent C2 = 2 := by
  rw [exponent_multiplicative, ZMod.exponent]

lemma lcm_4_4 : Nat.lcm 4 4 = 4 := by decide
lemma lcm_2_2 : Nat.lcm 2 2 = 2 := by decide
lemma lcm_4_2 : Nat.lcm 4 2 = 4 := by decide

lemma exponent_G44 : exponent G44 = 4 := by
  rw [exponent_prod, exponent_C4]
  exact lcm_4_4

lemma exponent_G422 : exponent G422 = 4 := by
  rw [exponent_prod, exponent_prod, exponent_C4, exponent_C2]
  have : lcm (4 : ℕ) (lcm (2 : ℕ) 2) = 4 := by decide
  convert this

lemma card_sq_C4 : Nat.card {x : C4 // x ^ 2 = 1} = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_sq_G44 : Nat.card {x : G44 // x ^ 2 = 1} = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_sq_G422 : Nat.card {x : G422 // x ^ 2 = 1} = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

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

lemma exponent_is_lcm_G44 : exponent G44 = Nat.lcm 4 4 := by
  rw [exponent_G44, lcm_4_4]

lemma exponent_is_lcm_G422 : exponent G422 = Nat.lcm 4 (Nat.lcm 2 2) := by
  rw [exponent_G422, lcm_2_2, lcm_4_2]

lemma lcm_elementary_G44 : Nat.lcm 4 4 = 4 := lcm_4_4

lemma lcm_elementary_G422 : Nat.lcm 4 (Nat.lcm 2 2) = 4 := by
  rw [lcm_2_2, lcm_4_2]

/-- Largest part of a partition, via folding `max`. -/
def largest (p : Multiset ℕ) : ℕ := p.fold Nat.max 0

lemma largest_singleton (n : ℕ) : largest {n} = n := by
  simp [largest, Multiset.fold_singleton]

lemma largest_cons (a : ℕ) (s : Multiset ℕ) : largest (a ::ₘ s) = Nat.max a (largest s) :=
  Multiset.fold_cons_left Nat.max 0 a s

lemma largest_two_ones : largest (1 ::ₘ {1}) = 1 := by
  rw [largest_cons, largest_singleton]; simp

lemma largest_two_one : largest (2 ::ₘ {1}) = 2 := by
  rw [largest_cons, largest_singleton]; simp

lemma largest_three_ones : largest (1 ::ₘ (1 ::ₘ {1})) = 1 := by
  rw [largest_cons, largest_cons, largest_singleton]; simp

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
      rw [hp', h, show ({2} : Multiset ℕ) = 2 ::ₘ 0 from rfl,
        show ({2, 1} : Multiset ℕ) = 2 ::ₘ {1} from rfl,
        show ({1} : Multiset ℕ) = 1 ::ₘ 0 from rfl, Multiset.cons_swap]
    · refine Or.inr (Or.inr ?_)
      rw [hp', h]
      rfl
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
    · subst hp' hq'
      have : largest ({2} : Multiset ℕ) = largest (1 ::ₘ {1}) := by
        simpa [show ({1, 1} : Multiset ℕ) = 1 ::ₘ {1} from rfl] using hmax
      rw [largest_singleton, largest_two_ones] at this
      cases this
    · subst hp' hq'
      have : largest (1 ::ₘ {1}) = largest ({2} : Multiset ℕ) := by
        simpa [show ({1, 1} : Multiset ℕ) = 1 ::ₘ {1} from rfl] using hmax
      rw [largest_two_ones, largest_singleton] at this
      cases this
    · rw [hp', hq']
  | 3, _ =>
    rcases partitions_three p (by omega) hp1 with hp' | hp' | hp'
      <;> rcases partitions_three q (by omega) hq1 with hq' | hq' | hq'
    · rw [hp', hq']
    · subst hp' hq'
      have : largest ({3} : Multiset ℕ) = largest (2 ::ₘ {1}) := by
        simpa [show ({2, 1} : Multiset ℕ) = 2 ::ₘ {1} from rfl] using hmax
      rw [largest_singleton, largest_two_one] at this
      cases this
    · subst hp' hq'
      have : largest ({3} : Multiset ℕ) = largest (1 ::ₘ (1 ::ₘ {1})) := by
        simpa [show ({1, 1, 1} : Multiset ℕ) = 1 ::ₘ (1 ::ₘ {1}) from rfl] using hmax
      rw [largest_singleton, largest_three_ones] at this
      cases this
    · subst hp' hq'
      have : largest (2 ::ₘ {1}) = largest ({3} : Multiset ℕ) := by
        simpa [show ({2, 1} : Multiset ℕ) = 2 ::ₘ {1} from rfl] using hmax
      rw [largest_two_one, largest_singleton] at this
      cases this
    · rw [hp', hq']
    · subst hp' hq'
      have : largest (2 ::ₘ {1}) = largest (1 ::ₘ (1 ::ₘ {1})) := by
        simpa [show ({2, 1} : Multiset ℕ) = 2 ::ₘ {1} from rfl,
          show ({1, 1, 1} : Multiset ℕ) = 1 ::ₘ (1 ::ₘ {1}) from rfl] using hmax
      rw [largest_two_one, largest_three_ones] at this
      cases this
    · subst hp' hq'
      have : largest (1 ::ₘ (1 ::ₘ {1})) = largest ({3} : Multiset ℕ) := by
        simpa [show ({1, 1, 1} : Multiset ℕ) = 1 ::ₘ (1 ::ₘ {1}) from rfl] using hmax
      rw [largest_three_ones, largest_singleton] at this
      cases this
    · subst hp' hq'
      have : largest (1 ::ₘ (1 ::ₘ {1})) = largest (2 ::ₘ {1}) := by
        simpa [show ({1, 1, 1} : Multiset ℕ) = 1 ::ₘ (1 ::ₘ {1}) from rfl,
          show ({2, 1} : Multiset ℕ) = 2 ::ₘ {1} from rfl] using hmax
      rw [largest_three_ones, largest_two_one] at this
      cases this
    · rw [hp', hq']
  | 0, h => cases h.false

lemma smallest_shared_max {n : ℕ} (p q : Multiset ℕ)
    (hp : p.sum = n) (hq : q.sum = n)
    (hp1 : ∀ x ∈ p, 1 ≤ x) (hq1 : ∀ x ∈ q, 1 ≤ x)
    (hne : p ≠ q) (hmax : largest p = largest q) : 4 ≤ n := by
  by_contra h
  have hn : n ≤ 3 := by omega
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
    exponent G44 = Nat.lcm 4 4 ∧
    exponent G422 = Nat.lcm 4 (Nat.lcm 2 2) ∧
    Nat.lcm 4 4 = 4 ∧
    Nat.lcm 4 (Nat.lcm 2 2) = 4 ∧
    (∀ p : Multiset ℕ, p.sum = 1 → (∀ x ∈ p, 1 ≤ x) → p = {1}) ∧
    (∀ p : Multiset ℕ, p.sum = 2 → (∀ x ∈ p, 1 ≤ x) → p = {2} ∨ p = {1, 1}) ∧
    (∀ p : Multiset ℕ, p.sum = 3 → (∀ x ∈ p, 1 ≤ x) →
      p = {3} ∨ p = {2, 1} ∨ p = {1, 1, 1}) ∧
    largest ({2} : Multiset ℕ) ≠ largest (1 ::ₘ {1}) ∧
    largest ({3} : Multiset ℕ) ≠ largest (2 ::ₘ {1}) ∧
    largest ({3} : Multiset ℕ) ≠ largest (1 ::ₘ (1 ::ₘ {1})) ∧
    largest (2 ::ₘ {1}) ≠ largest (1 ::ₘ (1 ::ₘ {1})) ∧
    (∀ (n : ℕ) (p q : Multiset ℕ),
      p.sum = n → q.sum = n → (∀ x ∈ p, 1 ≤ x) → (∀ x ∈ q, 1 ≤ x) →
      p ≠ q → largest p = largest q → 4 ≤ n) ∧
    (2 : ℕ) ^ 4 = 16 ∧
    ¬ falseClaim :=
  ⟨card_G44, card_G422, exponent_G44, exponent_G422, card_sq_G44, card_sq_G422, not_iso,
    exponent_is_lcm_G44, exponent_is_lcm_G422, lcm_elementary_G44, lcm_elementary_G422,
    partitions_one, partitions_two, partitions_three,
    by rw [largest_singleton, largest_two_ones]; simp,
    by rw [largest_singleton, largest_two_one]; simp,
    by rw [largest_singleton, largest_three_ones]; simp,
    by rw [largest_two_one, largest_three_ones]; simp,
    fun n p q => smallest_shared_max p q, two_pow_four, false_claim_fails⟩

end Trial
