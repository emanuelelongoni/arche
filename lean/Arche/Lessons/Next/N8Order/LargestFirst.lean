import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Antichain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! `set.order.false-largest-first.witness`: to take away a largest antichain again and again does
not always give the least number of antichains. -/

namespace Arche.Lessons.Next.N8Order.LargestFirst

open Finset

/-- `A` is an antichain in `S` with as many elements as possible, for the order `r`. -/
def Largest {α : Type*} (r : α → α → Prop) (S A : Finset α) : Prop :=
  (A ⊆ S ∧ IsAntichain r (A : Set α)) ∧
    ∀ B ⊆ S, IsAntichain r (B : Set α) → B.card ≤ A.card

/-- `Greedy r S L`: the list `L` arises from `S` if one takes away a largest antichain, then a
largest antichain of the rest, and so on until nothing is left. -/
inductive Greedy {α : Type*} [DecidableEq α] (r : α → α → Prop) :
    Finset α → List (Finset α) → Prop
  | done : Greedy r ∅ []
  | take {S A : Finset α} {L : List (Finset α)} (hS : S.Nonempty) (hA : Largest r S A)
      (hL : Greedy r (S \ A) L) : Greedy r S (A :: L)

/-- The two ways in which a list arises. -/
lemma Greedy.cases_iff {α : Type*} [DecidableEq α] {r : α → α → Prop} {S : Finset α}
    {L : List (Finset α)} (h : Greedy r S L) : (S = ∅ ∧ L = []) ∨
      ∃ A M, S.Nonempty ∧ L = A :: M ∧ Largest r S A ∧ Greedy r (S \ A) M := by
  induction h with
  | done => exact Or.inl ⟨rfl, rfl⟩
  | take hS hA hL _ => exact Or.inr ⟨_, _, hS, rfl, hA, hL⟩

/-- `S` is divided into the antichains of the list `L`. -/
def Divides {α : Type*} (r : α → α → Prop) (S : Finset α) (L : List (Finset α)) : Prop :=
  (∀ A ∈ L, A.Nonempty ∧ IsAntichain r (A : Set α)) ∧ L.Pairwise Disjoint ∧
    ∀ x, x ∈ S ↔ ∃ A ∈ L, x ∈ A

/-- The refuted claim: for every finite set `S` in a partially ordered set, the rule gives the
least possible number of antichains. -/
def Claim : Prop :=
  ∀ (α : Type) (_ : DecidableEq α) (r : α → α → Prop), IsPartialOrder α r →
    ∀ (S : Finset α) (L M : List (Finset α)), Greedy r S L → Divides r S M → L.length ≤ M.length

/-- The six numbers. -/
def six : Finset ℕ := {2, 3, 4, 5, 14, 30}

/-- Which of the six numbers divide each other. -/
lemma relations : ∀ x ∈ six, ∀ y ∈ six, (x ∣ y ∧ x ≠ y ↔
    (x = 2 ∧ (y = 4 ∨ y = 14 ∨ y = 30)) ∨ ((x = 3 ∨ x = 5) ∧ y = 30)) := by decide

/-- Step 1. With `2` only `3` and `5` can stand, and with `30` only `4` and `14`; an antichain
without `2` and `30` lies in `{3, 4, 5, 14}`. -/
lemma antichains {B : Finset ℕ} (hB : B ⊆ six) (h : IsAntichain (· ∣ ·) (B : Set ℕ)) :
    B ⊆ {2, 3, 5} ∨ B ⊆ {4, 14, 30} ∨ B ⊆ {3, 4, 5, 14} := by
  have free : ∀ x ∈ B, ∀ y ∈ B, ¬ (x ∣ y ∧ x ≠ y) := fun x hx y hy hxy => h hx hy hxy.2 hxy.1
  by_cases h2 : 2 ∈ B
  · left
    intro y hy
    have := mt (relations 2 (hB h2) y (hB hy)).2 (free 2 h2 y hy)
    have hs := hB hy
    simp only [six, mem_insert, mem_singleton] at hs ⊢
    omega
  by_cases h30 : 30 ∈ B
  · right; left
    intro x hx
    have := mt (relations x (hB hx) 30 (hB h30)).2 (free x hx 30 h30)
    have hs := hB hx
    simp only [six, mem_insert, mem_singleton] at hs ⊢
    omega
  · right; right
    intro x hx
    have hs := hB hx
    have a : x ≠ 2 := fun e => h2 (e ▸ hx)
    have b : x ≠ 30 := fun e => h30 (e ▸ hx)
    simp only [six, mem_insert, mem_singleton] at hs ⊢
    omega

lemma antichain_four : IsAntichain (· ∣ ·) (({3, 4, 5, 14} : Finset ℕ) : Set ℕ) := by
  intro x hx y hy hne h
  exact (by decide : ∀ x ∈ ({3, 4, 5, 14} : Finset ℕ), ∀ y ∈ ({3, 4, 5, 14} : Finset ℕ),
    x ≠ y → ¬ x ∣ y) x hx y hy hne h

/-- Step 1. The set `{3, 4, 5, 14}` is the only largest antichain. -/
lemma largest_iff (A : Finset ℕ) : Largest (· ∣ ·) six A ↔ A = {3, 4, 5, 14} := by
  constructor
  · rintro ⟨⟨hA, h⟩, hmax⟩
    have h4 : 4 ≤ A.card := hmax {3, 4, 5, 14} (by decide) antichain_four
    rcases antichains hA h with h | h | h
    · exact absurd (h4.trans (card_le_card h)) (by decide)
    · exact absurd (h4.trans (card_le_card h)) (by decide)
    · exact eq_of_subset_of_card_le h h4
  · rintro rfl
    refine ⟨⟨by decide, antichain_four⟩, fun B hB h => ?_⟩
    rcases antichains hB h with h | h | h
    · exact (card_le_card h).trans (by decide)
    · exact (card_le_card h).trans (by decide)
    · exact card_le_card h

lemma antichain_singleton (x : ℕ) : IsAntichain (· ∣ ·) (({x} : Finset ℕ) : Set ℕ) := by
  simp

/-- Step 1. An antichain in `{2, 30}` has at most one element, since `2` divides `30`. -/
lemma rest_card {B : Finset ℕ} (hB : B ⊆ {2, 30}) (h : IsAntichain (· ∣ ·) (B : Set ℕ)) :
    B.card ≤ 1 := by
  by_contra hc
  have : B = {2, 30} := eq_of_subset_of_card_le hB (by
    have : ({2, 30} : Finset ℕ).card = 2 := by decide
    omega)
  subst this
  exact h (by simp : (2 : ℕ) ∈ _) (by simp : (30 : ℕ) ∈ _) (by norm_num) (by norm_num)

/-- A largest antichain in a set with one element is the set itself. -/
lemma largest_one {x : ℕ} {A : Finset ℕ} (h : Largest (· ∣ ·) {x} A) : A = {x} :=
  eq_of_subset_of_card_le h.1.1 (h.2 {x} (Subset.refl _) (antichain_singleton x))

/-- Step 1. The rule gives three antichains, whatever one takes from `{2, 30}` first. -/
lemma greedy_three {L : List (Finset ℕ)} (h : Greedy (· ∣ ·) six L) :
    L = [{3, 4, 5, 14}, {2}, {30}] ∨ L = [{3, 4, 5, 14}, {30}, {2}] := by
  have last : ∀ (x : ℕ) (L : List (Finset ℕ)), Greedy (· ∣ ·) {x} L → L = [{x}] := by
    intro x L h
    rcases h.cases_iff with ⟨h, -⟩ | ⟨A, M, -, rfl, hA, hL⟩
    · simp at h
    obtain rfl := largest_one hA
    rw [sdiff_self] at hL
    rcases hL.cases_iff with ⟨-, rfl⟩ | ⟨_, _, h, -⟩
    · rfl
    · simp at h
  rcases h.cases_iff with ⟨h, -⟩ | ⟨A, M, -, rfl, hA, hL⟩
  · exact absurd h (by decide)
  obtain rfl := (largest_iff _).1 hA
  rw [show six \ {3, 4, 5, 14} = {2, 30} by decide] at hL
  rcases hL.cases_iff with ⟨h, -⟩ | ⟨A, M, -, rfl, hA, hL⟩
  · exact absurd h (by decide)
  have h1 : A.card = 1 := le_antisymm (rest_card hA.1.1 hA.1.2)
    (hA.2 {2} (by decide) (antichain_singleton 2))
  obtain ⟨x, rfl⟩ := card_eq_one.1 h1
  have hx := hA.1.1 (mem_singleton_self x)
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [show ({2, 30} : Finset ℕ) \ {2} = {30} by decide] at hL
    rw [last _ _ hL]
    exact Or.inl rfl
  · rw [show ({2, 30} : Finset ℕ) \ {30} = {2} by decide] at hL
    rw [last _ _ hL]
    exact Or.inr rfl

/-- Step 1. The rule can be carried out. -/
lemma greedy_exists : Greedy (· ∣ ·) six [{3, 4, 5, 14}, {2}, {30}] := by
  refine .take (by decide) ((largest_iff _).2 rfl) ?_
  rw [show six \ {3, 4, 5, 14} = {2, 30} by decide]
  refine .take (by decide) ⟨⟨by decide, antichain_singleton 2⟩, fun B hB h => rest_card hB h⟩ ?_
  rw [show ({2, 30} : Finset ℕ) \ {2} = {30} by decide]
  refine .take (by decide) ⟨⟨by decide, antichain_singleton 30⟩,
    fun B hB _ => card_le_card hB⟩ ?_
  rw [sdiff_self]
  exact .done

/-- Step 1. The two antichains `{2, 3, 5}` and `{4, 14, 30}`. -/
lemma two_antichains : Divides (· ∣ ·) six [{2, 3, 5}, {4, 14, 30}] := by
  have h1 : ∀ x ∈ ({2, 3, 5} : Finset ℕ), ∀ y ∈ ({2, 3, 5} : Finset ℕ), x ≠ y → ¬ x ∣ y := by
    decide
  have h2 : ∀ x ∈ ({4, 14, 30} : Finset ℕ), ∀ y ∈ ({4, 14, 30} : Finset ℕ), x ≠ y → ¬ x ∣ y := by
    decide
  refine ⟨?_, by simp, fun x => by simp [six]; tauto⟩
  intro A hA
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl
  · exact ⟨by decide, fun x hx y hy => h1 x hx y hy⟩
  · exact ⟨by decide, fun x hx y hy => h2 x hx y hy⟩

/-- Step 2. `2, 30` is a longest chain of the six numbers: no chain has three elements, since the
six numbers are the union of two antichains. -/
lemma chain_le_two {C : Finset ℕ} (hC : C ⊆ six) (h : IsChain (· ∣ ·) (C : Set ℕ)) :
    C.card ≤ 2 := by
  have one : ∀ A : Finset ℕ, IsAntichain (· ∣ ·) (A : Set ℕ) → (C ∩ A).card ≤ 1 := by
    intro A hA
    refine card_le_one.2 fun a ha b hb => ?_
    by_contra hne
    rw [mem_inter] at ha hb
    rcases h ha.1 hb.1 hne with h | h
    · exact hA ha.2 hb.2 hne h
    · exact hA hb.2 ha.2 (Ne.symm hne) h
  obtain ⟨hA, -, hcov⟩ := two_antichains
  have hsub : C ⊆ (C ∩ {2, 3, 5}) ∪ (C ∩ {4, 14, 30}) := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := (hcov x).1 (hC hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact mem_union_left _ (mem_inter.2 ⟨hx, hxA⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hx, hxA⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := one _ (hA {2, 3, 5} (by simp)).2
  have := one _ (hA {4, 14, 30} (by simp)).2
  omega

/-- Step 2. In every partially ordered set, a finite chain that is not empty and is as long as
possible begins with a minimal element. -/
lemma minimal_meets {P : Type*} [PartialOrder P] {C : Finset P} (hne : C.Nonempty)
    (hC : IsChain (· ≤ ·) (C : Set P))
    (hmax : ∀ D : Finset P, IsChain (· ≤ ·) (D : Set P) → D.card ≤ C.card) :
    ∃ x ∈ C, IsMin x := by
  classical
  obtain ⟨x, hx⟩ := C.exists_minimal hne
  have least : ∀ c ∈ C, x ≤ c := fun c hc => (hC.total hx.prop hc).elim id fun h => hx.le_of_le hc h
  refine ⟨x, hx.prop, fun y hy => ?_⟩
  by_contra hxy
  have hlt : y < x := lt_of_le_not_ge hy hxy
  have hyC : y ∉ C := fun h => absurd (least y h) hxy
  have := hmax (insert y C) (by
    rw [coe_insert]
    exact hC.insert fun c hc _ => Or.inl (hlt.le.trans (least c hc)))
  rw [card_insert_of_notMem hyC] at this
  omega

/-- `set.order.false-largest-first.witness`. For the six numbers `2, 3, 4, 5, 14, 30` under
divisibility `{3, 4, 5, 14}` is the only largest antichain, the rule can be carried out and always
gives three antichains, and there is a division into two; so the claim is false. The first set
misses the longest chain `2, 30`, while the minimal elements of a partially ordered set meet every
longest chain. -/
theorem largest_first :
    (∀ A, Largest (· ∣ ·) six A ↔ A = {3, 4, 5, 14}) ∧
    (∃ L, Greedy (· ∣ ·) six L) ∧ (∀ L, Greedy (· ∣ ·) six L → L.length = 3) ∧
    Divides (· ∣ ·) six [{2, 3, 5}, {4, 14, 30}] ∧
    ¬ Claim ∧
    (({2, 30} : Finset ℕ) ⊆ six ∧ IsChain (· ∣ ·) (({2, 30} : Finset ℕ) : Set ℕ) ∧
      (∀ C ⊆ six, IsChain (· ∣ ·) (C : Set ℕ) → C.card ≤ ({2, 30} : Finset ℕ).card) ∧
      Disjoint ({3, 4, 5, 14} : Finset ℕ) {2, 30}) ∧
    (∀ (P : Type*) [PartialOrder P] (C : Finset P), C.Nonempty → IsChain (· ≤ ·) (C : Set P) →
      (∀ D : Finset P, IsChain (· ≤ ·) (D : Set P) → D.card ≤ C.card) → ∃ x ∈ C, IsMin x) := by
  refine ⟨largest_iff, ⟨_, greedy_exists⟩, fun L h => ?_, two_antichains, fun claim => ?_,
    ⟨by decide, ?_, fun C hC h => ?_, by decide⟩, fun P _ C => minimal_meets⟩
  · rcases greedy_three h with rfl | rfl <;> rfl
  · have order : IsPartialOrder ℕ (· ∣ ·) :=
      { refl := dvd_refl, trans := fun _ _ _ => dvd_trans, antisymm := fun _ _ => Nat.dvd_antisymm }
    have := claim ℕ inferInstance (· ∣ ·) order six _ _ greedy_exists two_antichains
    simp at this
  · rw [coe_pair]
    exact IsChain.pair (by norm_num)
  · exact (chain_le_two hC h).trans (by decide)

end Arche.Lessons.Next.N8Order.LargestFirst
