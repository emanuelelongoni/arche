import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Arche.Lessons.Next.N7Moves.Pairs
open Finset

/-! ### Two by two -/

section Cancel
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The set `{x, τ x}`. -/
def pair (τ : X → X) (x : X) : Finset X := {x, τ x}

/-- All the sets `{x, τ x}`. -/
def pairs (τ : X → X) : Finset (Finset X) := univ.image (pair τ)

/-- The elements that `τ` leaves alone. -/
def fixed (τ : X → X) : Finset X := {x | τ x = x}

variable {τ : X → X}

lemma mem_fixed {x : X} : x ∈ fixed τ ↔ τ x = x := by simp [fixed]

omit [Fintype X] in
/-- Step 1. A set that contains `z` is the set of `z`. -/
lemma pair_eq (h : ∀ x, τ (τ x) = x) {x z : X} (hz : z ∈ pair τ x) : pair τ z = pair τ x := by
  rcases mem_insert.mp hz with rfl | hz
  · rfl
  · rw [mem_singleton.mp hz, pair, pair, h, pair_comm]

/-- Step 1. Two of the sets that have a common element are equal. -/
lemma disjoint_pairs (h : ∀ x, τ (τ x) = x) :
    (pairs τ : Set (Finset X)).PairwiseDisjoint id := by
  intro B hB C hC ne
  obtain ⟨x, -, rfl⟩ := mem_image.mp (mem_coe.mp hB)
  obtain ⟨y, -, rfl⟩ := mem_image.mp (mem_coe.mp hC)
  rw [Function.onFun, id, id, disjoint_left]
  exact fun z hx hy => ne ((pair_eq h hx).symm.trans (pair_eq h hy))

/-- Step 1. Every element lies in one of the sets. -/
lemma cover : (pairs τ).biUnion id = univ :=
  eq_univ_of_forall fun x =>
    mem_biUnion.mpr ⟨pair τ x, mem_image_of_mem _ (mem_univ x), mem_insert_self _ _⟩

/-- Step 1. The set has one element if `x` is fixed and two otherwise. -/
lemma card_pair (x : X) : #(pair τ x) = if x ∈ fixed τ then 1 else 2 := by
  split_ifs with h
  · simp [pair, mem_fixed.mp h]
  · exact Finset.card_pair fun e => h (mem_fixed.mpr e.symm)

/-- A sum over `X`, set by set. The sets with one element give the sum over `F`. -/
lemma sum_split {M : Type*} [AddCommMonoid M] (h : ∀ x, τ (τ x) = x) (f : X → M) :
    ∑ x, f x = ∑ x ∈ fixed τ, f x + ∑ B ∈ pairs τ with #B = 2, ∑ x ∈ B, f x := by
  have one : ∑ B ∈ pairs τ with ¬ #B = 2, ∑ x ∈ B, f x = ∑ x ∈ fixed τ, f x := by
    have e : (pairs τ).filter (fun B => ¬ #B = 2) = (fixed τ).image fun x => {x} := by
      ext B
      simp only [pairs, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hB⟩
        rw [card_pair] at hB
        have hx : x ∈ fixed τ := by by_contra n; simp [n] at hB
        exact ⟨x, hx, by simp [pair, mem_fixed.mp hx]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, by simp [pair, mem_fixed.mp hx]⟩, by simp⟩
    rw [e, sum_image fun _ _ _ _ e => singleton_injective e]
    simp
  rw [← cover (τ := τ), sum_biUnion (disjoint_pairs h), ← one, add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- comb.moves.cancel.proof. Parts (a) and (b), with the count `|X| = |F| + 2p`, where `p` is the
number of sets `{x, τ x}` that have two elements. -/
theorem cancel (τ : X → X) (h : ∀ x, τ (τ x) = x) :
    Fintype.card X = #(fixed τ) + 2 * #{B ∈ pairs τ | #B = 2} ∧
    (Even (Fintype.card X) ↔ Even #(fixed τ)) ∧
    ∀ {G : Type*} [AddCommGroup G] (w : X → G), (∀ x, x ∉ fixed τ → w (τ x) = -w x) →
      ∑ x, w x = ∑ x ∈ fixed τ, w x := by
  -- Step 2.
  have count : Fintype.card X = #(fixed τ) + 2 * #{B ∈ pairs τ | #B = 2} := by
    have := sum_split h fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one, card_univ] at this
    rw [this, sum_const_nat fun B hB => (mem_filter.mp hB).2, mul_comm]
  refine ⟨count, by rw [count, Nat.even_add]; simp, fun w hw => ?_⟩
  -- Step 3.
  rw [sum_split h w, add_eq_left]
  refine sum_eq_zero ?_
  intro B hB
  obtain ⟨hB, two⟩ := mem_filter.mp hB
  obtain ⟨x, -, rfl⟩ := mem_image.mp hB
  have hx : x ∉ fixed τ := by intro n; simp [card_pair, n] at two
  rw [pair, sum_pair fun e => hx (mem_fixed.mpr e.symm), hw x hx, add_neg_cancel]

/-- Part (a) of `cancel` for a finite set inside a type. -/
lemma even_on {Y : Type*} [DecidableEq Y] (s : Finset Y) (f : Y → Y) (maps : ∀ x ∈ s, f x ∈ s)
    (back : ∀ x ∈ s, f (f x) = x) : Even #s ↔ Even #{x ∈ s | f x = x} := by
  have := (cancel.{_, 0} (fun x : s => (⟨f x, maps x x.2⟩ : s)) fun x => Subtype.ext (back x x.2)).2.1
  rw [Fintype.card_coe] at this
  rw [this]
  have e : #(fixed fun x : s => (⟨f x, maps x x.2⟩ : s)) = #{x ∈ s | f x = x} := by
    refine card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ => Subtype.ext) ?_
    · intro x hx
      exact mem_filter.mpr ⟨x.2, congrArg Subtype.val (mem_fixed.mp hx)⟩
    · intro x hx
      obtain ⟨h, e⟩ := mem_filter.mp hx
      exact ⟨⟨x, h⟩, mem_fixed.mpr (Subtype.ext e), rfl⟩
  rw [e]

end Cancel

/-! ### Two that go to the same place -/

/-- comb.moves.false-sign-change, the claim that is refuted. -/
def SignChangeClaim : Prop :=
  ∀ (X : Type) [Fintype X] (even : X → Prop) [DecidablePred even] (f : X → X),
    (∀ x, even (f x) ↔ ¬ even x) → #{x | even x} = #{x | ¬ even x}

/-- The set of the example. -/
inductive Three | a | b | c
  deriving DecidableEq, Fintype

open Three

/-- Only `a` is even. -/
abbrev isEven (x : Three) : Prop := x = a

/-- The map of the example. -/
def go : Three → Three
  | a => b
  | b => a
  | c => a

/-- What is true: an injective map that changes the kind. -/
theorem injective_repair {X : Type*} [Fintype X] (even : X → Prop) [DecidablePred even]
    (f : X → X) (change : ∀ x, even (f x) ↔ ¬ even x) (inj : Function.Injective f) :
    #{x | even x} = #{x | ¬ even x} := by
  apply le_antisymm
  · refine card_le_card_of_injOn f (fun x hx => ?_) inj.injOn
    simpa [change] using hx
  · refine card_le_card_of_injOn f (fun x hx => ?_) inj.injOn
    simpa [change] using hx

/-- With `f (f x) = x` the claim is part (b) of `cancel` for the function `w = ±1`. -/
theorem involution_repair {X : Type*} [Fintype X] (even : X → Prop) [DecidablePred even]
    (f : X → X) (change : ∀ x, even (f x) ↔ ¬ even x) (back : ∀ x, f (f x) = x) :
    #{x | even x} = #{x | ¬ even x} := by
  classical
  have none : fixed f = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := change x
    rw [mem_fixed.mp hx] at this
    tauto
  have := (cancel.{_, 0} f back).2.2 (fun x => if even x then (1 : ℤ) else -1) fun x _ => by
    by_cases h : even x <;> simp [change, h]
  rw [none, sum_empty, sum_ite, sum_const, sum_const] at this
  simp only [nsmul_eq_mul, mul_one, mul_neg] at this
  omega

/-- comb.moves.false-sign-change.witness. The example, the place where the argument breaks, and
the two conditions under which the claim holds. -/
theorem falseSignChange :
    ¬ SignChangeClaim ∧
    ((∀ x, isEven (go x) ↔ ¬ isEven x) ∧ #{x | isEven x} = 1 ∧ #{x | ¬ isEven x} = 2) ∧
    (go c = a ∧ go (go c) = b ∧ b ≠ c) ∧
    (∀ (X : Type) [Fintype X] (even : X → Prop) [DecidablePred even] (f : X → X),
      (∀ x, even (f x) ↔ ¬ even x) → ((∀ x, f (f x) = x) ∨ Function.Injective f) →
        #{x | even x} = #{x | ¬ even x}) := by
  have ex : (∀ x, isEven (go x) ↔ ¬ isEven x) ∧ #{x | isEven x} = 1 ∧ #{x | ¬ isEven x} = 2 := by
    decide
  refine ⟨fun claim => ?_, ex, by decide, ?_⟩
  · have := claim Three isEven go ex.1
    rw [ex.2.1, ex.2.2] at this
    omega
  · rintro X _ even _ f change (back | inj)
    · exact involution_repair even f change back
    · exact injective_repair even f change inj

/-! ### Seven, eight and nine -/

/-- The sums of different positive integers with the value `n`, each given by the set of terms. -/
def sums (n : ℕ) : Finset (Finset ℕ) := {S ∈ (Icc 1 n).powerset | ∑ x ∈ S, x = n}

lemma mem_sums {n : ℕ} {S : Finset ℕ} : S ∈ sums n ↔ (∀ x ∈ S, 0 < x) ∧ ∑ x ∈ S, x = n := by
  simp only [sums, mem_filter, mem_powerset]
  refine and_congr_left fun e => ⟨fun h x hx => (mem_Icc.mp (h hx)).1, fun h x hx => ?_⟩
  exact mem_Icc.mpr ⟨h x hx, e ▸ single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx⟩

/-- The largest term. -/
def top (S : Finset ℕ) : ℕ := S.sup id

/-- The first rule takes the term `1` away: there is a `1`, and there are other terms. -/
def Take (S : Finset ℕ) : Prop := 1 ∈ S ∧ 2 ≤ #S

/-- The first rule makes a new term `1`: there is no `1`, the largest term minus `1` is not a
term already, and the largest term is not `2`. -/
def Give (S : Finset ℕ) : Prop := S.Nonempty ∧ 1 ∉ S ∧ top S - 1 ∉ S ∧ top S ≠ 2

instance : DecidablePred Take := fun S => by unfold Take; infer_instance
instance : DecidablePred Give := fun S => by unfold Give; infer_instance

/-- The first rule. Where it is not allowed, the sum is left alone. -/
def rule (S : Finset ℕ) : Finset ℕ :=
  if Take S then insert (top S + 1) ((S.erase 1).erase (top S))
  else if Give S then insert 1 (insert (top S - 1) (S.erase (top S)))
  else S

lemma top_mem {S : Finset ℕ} (h : S.Nonempty) : top S ∈ S := by
  obtain ⟨x, hx, e⟩ := exists_mem_eq_sup S h id
  rw [top, e]; exact hx

lemma le_top {S : Finset ℕ} {x : ℕ} (h : x ∈ S) : x ≤ top S := le_sup (f := id) h

lemma top_eq {S : Finset ℕ} {m : ℕ} (h : m ∈ S) (all : ∀ x ∈ S, x ≤ m) : top S = m :=
  le_antisymm (Finset.sup_le all) (le_top h)

/-- Taking the `1` away can be undone, and the number of terms falls by one. -/
lemma take_spec {S : Finset ℕ} (pos : ∀ x ∈ S, 0 < x) (h : Take S) :
    Give (rule S) ∧ rule (rule S) = S ∧ #(rule S) + 1 = #S ∧
      ∑ x ∈ rule S, x = ∑ x ∈ S, x ∧ ∀ x ∈ rule S, 0 < x := by
  obtain ⟨one, two⟩ := h
  have hm := top_mem ⟨1, one⟩
  obtain ⟨y, hy, y1⟩ := exists_mem_ne (by omega : 1 < #S) 1
  have big : 2 ≤ top S := by have := le_top hy; have := pos y hy; omega
  have hm' : top S ∈ S.erase 1 := mem_erase.mpr ⟨by omega, hm⟩
  have out : top S + 1 ∉ (S.erase 1).erase (top S) := fun h => by
    have := le_top (mem_of_mem_erase (mem_of_mem_erase h)); omega
  have e : rule S = insert (top S + 1) ((S.erase 1).erase (top S)) := ite_eq_left ⟨one, two⟩
  have t : top (rule S) = top S + 1 := by
    rw [e]
    refine top_eq (mem_insert_self _ _) fun x hx => ?_
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · have := le_top (mem_of_mem_erase (mem_of_mem_erase hx)); omega
  have no1 : 1 ∉ rule S := by rw [e]; simp; omega
  have g : Give (rule S) := by
    refine ⟨⟨_, e ▸ mem_insert_self _ _⟩, no1, ?_, by omega⟩
    rw [t, Nat.add_sub_cancel, e]
    simp
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [rule, ite_eq_right fun h => no1 h.1, ite_eq_left g, t, Nat.add_sub_cancel, e, erase_insert out,
      insert_erase hm', insert_erase one]
  · rw [e, card_insert_of_notMem out, card_erase_add_one hm', card_erase_add_one one]
  · have a := add_sum_erase S (fun x => x) one
    have b := add_sum_erase _ (fun x => x) hm'
    rw [e, sum_insert out]
    omega
  · intro x hx
    rw [e] at hx
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · exact pos x (mem_of_mem_erase (mem_of_mem_erase hx))

/-- Making a new `1` can be undone, and the number of terms grows by one. -/
lemma give_spec {S : Finset ℕ} (pos : ∀ x ∈ S, 0 < x) (h : Give S) :
    Take (rule S) ∧ rule (rule S) = S ∧ #(rule S) = #S + 1 ∧
      ∑ x ∈ rule S, x = ∑ x ∈ S, x ∧ ∀ x ∈ rule S, 0 < x := by
  have h' := h
  obtain ⟨ne, one, below, two⟩ := h
  have hm := top_mem ne
  have big : 3 ≤ top S := by
    have := pos _ hm
    have : top S ≠ 1 := fun e => one (e ▸ hm)
    omega
  have o1 : top S - 1 ∉ S.erase (top S) := fun h => below (mem_of_mem_erase h)
  have o2 : 1 ∉ insert (top S - 1) (S.erase (top S)) := by
    simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨by omega, fun _ => one⟩
  have e : rule S = insert 1 (insert (top S - 1) (S.erase (top S))) := by
    rw [rule, ite_eq_right fun h => one h.1, ite_eq_left h']
  have c : #(rule S) = #S + 1 := by
    rw [e, card_insert_of_notMem o2, card_insert_of_notMem o1, card_erase_add_one hm]
  have t : top (rule S) = top S - 1 := by
    rw [e]
    refine top_eq (mem_insert_of_mem (mem_insert_self _ _)) fun x hx => ?_
    rcases mem_insert.mp hx with rfl | hx
    · omega
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · obtain ⟨n, hx⟩ := mem_erase.mp hx
      have := le_top hx; omega
  have g : Take (rule S) := ⟨e ▸ mem_insert_self _ _, by have := card_pos.mpr ne; omega⟩
  refine ⟨g, ?_, c, ?_, ?_⟩
  · rw [rule, ite_eq_left g, t, Nat.sub_add_cancel (by omega), e, erase_insert o2, erase_insert o1,
      insert_erase hm]
  · have a := add_sum_erase S (fun x => x) hm
    rw [e, sum_insert o2, sum_insert o1]
    omega
  · intro x hx
    rw [e] at hx
    rcases mem_insert.mp hx with rfl | hx
    · omega
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · exact pos x (mem_of_mem_erase hx)

/-- comb.moves.eg-seven-eight-nine. The first rule in general; the tables of eight, seven and
nine; and the move that pairs the two sums that the rule leaves over for nine. -/
theorem sevenEightNine :
    -- Where the rule is allowed, it gives a sum of the same number, changes the number of terms by
    -- one, is allowed again, and used twice it changes nothing.
    (∀ n, ∀ S ∈ sums n, Take S ∨ Give S →
      rule S ∈ sums n ∧ (#(rule S) = #S + 1 ∨ #(rule S) + 1 = #S) ∧
      (Take (rule S) ∨ Give (rule S)) ∧ rule (rule S) = S) ∧
    -- Eight.
    (sums 8 = {{8}, {7, 1}, {6, 2}, {5, 2, 1}, {5, 3}, {4, 3, 1}} ∧ #(sums 8) = 6 ∧
      rule {8} = {7, 1} ∧ rule {6, 2} = {5, 2, 1} ∧ rule {5, 3} = {4, 3, 1} ∧
      #{S ∈ sums 8 | Even #S} = 3 ∧ #{S ∈ sums 8 | ¬ Even #S} = 3) ∧
    -- Seven.
    (sums 7 = {{7}, {6, 1}, {5, 2}, {4, 2, 1}, {4, 3}} ∧
      rule {7} = {6, 1} ∧ rule {5, 2} = {4, 2, 1} ∧
      {S ∈ sums 7 | ¬ (Take S ∨ Give S)} = {{4, 3}} ∧
      #{S ∈ sums 7 | Even #S} = 3 ∧ #{S ∈ sums 7 | ¬ Even #S} = 2) ∧
    -- Nine.
    (sums 9 = {{9}, {8, 1}, {7, 2}, {6, 2, 1}, {6, 3}, {5, 3, 1}, {5, 4}, {4, 3, 2}} ∧
      rule {9} = {8, 1} ∧ rule {7, 2} = {6, 2, 1} ∧ rule {6, 3} = {5, 3, 1} ∧
      {S ∈ sums 9 | ¬ (Take S ∨ Give S)} = {{5, 4}, {4, 3, 2}} ∧
      #{S ∈ sums 9 | Even #S} = 4 ∧ #{S ∈ sums 9 | ¬ Even #S} = 4 ∧
      (({4, 3, 2} : Finset ℕ).erase 2).image (· + 1) = {5, 4}) := by
  refine ⟨fun n S hS h => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain ⟨pos, e⟩ := mem_sums.mp hS
  rcases h with h | h
  · obtain ⟨a, b, c, d, p⟩ := take_spec pos h
    exact ⟨mem_sums.mpr ⟨p, d.trans e⟩, .inr c, .inr a, b⟩
  · obtain ⟨a, b, c, d, p⟩ := give_spec pos h
    exact ⟨mem_sums.mpr ⟨p, d.trans e⟩, .inl c, .inl a, b⟩

end Arche.Lessons.Next.N7Moves.Pairs
