import Arche.Lessons.GroupProofs.Order.LevelsOfFinitePosets

/-! `set.order.false-short-chains.witness`: a partially ordered set in which every chain is finite
need not be a union of finitely many antichains. -/

namespace Arche.Lessons.Next.N8Order.ShortChains

open GroupProofs.Order.LevelsOfFinitePosets

/-- The refuted claim: if every chain of a partially ordered set is finite, then the set is a union
of finitely many antichains. -/
def Claim : Prop :=
  ∀ (P : Type) [PartialOrder P], (∀ C : Set P, IsChain (· ≤ ·) C → C.Finite) →
    ∃ (m : ℕ) (A : Fin m → Set P), (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ ⋃ i, A i = Set.univ

/-- Step 1. The pairs `(n, k)` of whole numbers with `1 ≤ k ≤ n`. -/
@[ext] structure Pair where
  n : ℕ
  k : ℕ
  one_le : 1 ≤ k
  le_n : k ≤ n

/-- Step 1. `(n, k) ≤ (n', k')` means `n = n'` and `k ≤ k'`. -/
instance : PartialOrder Pair where
  le p q := p.n = q.n ∧ p.k ≤ q.k
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Pair.ext h.1 (h.2.antisymm h'.2)

lemma le_def (p q : Pair) : p ≤ q ↔ p.n = q.n ∧ p.k ≤ q.k := Iff.rfl

/-- Step 1. The pairs `(n, 1), …, (n, n)`. -/
def row (n : ℕ) : Set Pair := {p | p.n = n}

/-- The pairs `(n, 1), …, (n, n)` as a list without repetition. -/
def entry (n : ℕ) (i : Fin n) : Pair := ⟨n, i + 1, by omega, by omega⟩

lemma entry_injective (n : ℕ) : Function.Injective (entry n) := fun i j h => by
  have : (i : ℕ) + 1 = j + 1 := congrArg Pair.k h
  exact Fin.ext (by omega)

lemma row_eq (n : ℕ) : row n = Set.range (entry n) := by
  ext p
  constructor
  · rintro rfl
    have := p.one_le
    have := p.le_n
    exact ⟨⟨p.k - 1, by omega⟩, Pair.ext rfl (by change p.k - 1 + 1 = p.k; omega)⟩
  · rintro ⟨i, rfl⟩
    rfl

/-- Step 1. The pairs `(n, 1), …, (n, n)` form a chain. -/
lemma row_chain (n : ℕ) : IsChain (· ≤ ·) (row n) := by
  intro p hp q hq _
  have h : p.n = q.n := Eq.trans hp (Eq.symm hq)
  exact (le_total p.k q.k).imp (fun hk => ⟨h, hk⟩) fun hk => ⟨h.symm, hk⟩

/-- Step 1. The chain `(n, 1), …, (n, n)` has `n` elements. -/
lemma row_ncard (n : ℕ) : (row n).Finite ∧ (row n).ncard = n := by
  rw [row_eq]
  refine ⟨Set.finite_range _, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (entry_injective n), Set.ncard_univ]
  simp

/-- Step 1. A chain has only pairs with the same `n`. -/
lemma chain_in_row {C : Set Pair} (hC : IsChain (· ≤ ·) C) {p : Pair} (hp : p ∈ C) :
    C ⊆ row p.n := by
  intro q hq
  rcases hC.total hq hp with h | h
  · exact h.1
  · exact h.1.symm

/-- Step 1. So every chain is finite. -/
lemma chain_finite {C : Set Pair} (hC : IsChain (· ≤ ·) C) : C.Finite := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact Set.finite_empty
  · exact (row_ncard p.n).1.subset (chain_in_row hC hp)

/-- Step 1. Two of the pairs `(n, 1), …, (n, n)` never lie in one antichain, so antichains that
contain all these pairs are at least `n` in number. -/
lemma antichains_ge {n m : ℕ} (A : Fin m → Set Pair) (hA : ∀ i, IsAntichain (· ≤ ·) (A i))
    (hcov : row n ⊆ ⋃ i, A i) : n ≤ m := by
  have h : ∀ i : Fin n, ∃ j, entry n i ∈ A j := fun i => Set.mem_iUnion.1 (hcov rfl)
  choose g hg using h
  have inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hj := hg j
    rw [← hij] at hj
    have hne' : entry n i ≠ entry n j := fun e => hne (entry_injective n e)
    rcases row_chain n (show entry n i ∈ row n from rfl) (show entry n j ∈ row n from rfl) hne'
      with h | h
    · exact hA _ (hg i) hj hne' h
    · exact hA _ hj (hg i) (Ne.symm hne') h
  simpa using Fintype.card_le_of_injective g inj

/-- Step 2. If no chain has more than `n` elements, then `n` antichains are enough: the elements of
the same height form an antichain. The set may be infinite. -/
lemma bounded_chains {P : Type*} [PartialOrder P] {n : ℕ}
    (hn : ∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ n) :
    ∃ A : Fin n → Set P, (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ ⋃ i, A i = Set.univ := by
  have height : ∀ x : P, ∃ k, IsHeightAt x k := by
    intro x
    have hb : BddAbove {k | ∃ C : Finset P,
        IsChain (· ≤ ·) (C : Set P) ∧ IsGreatest (C : Set P) x ∧ C.card = k + 1} :=
      ⟨n, fun k ⟨C, hC, _, hk⟩ => by have := hn C hC; omega⟩
    exact ⟨_, Nat.sSup_mem ⟨0, {x}, by simp, by simp, by simp⟩ hb, fun _ hk => le_csSup hb hk⟩
  choose h hh using height
  have lt : ∀ x, h x < n := fun x => by
    obtain ⟨C, hC, _, hk⟩ := (hh x).1
    have := hn C hC
    omega
  refine ⟨fun i => {x | h x = i}, fun i x hx y hy hne hle => ?_, ?_⟩
  · have := heightAt_lt (lt_of_le_of_ne hle hne) (hh x) (hh y)
    rw [show h x = i from hx, show h y = i from hy] at this
    exact lt_irrefl _ this
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⟨h x, lt x⟩, rfl⟩

/-- `set.order.false-short-chains.witness`. In the set of the pairs `(n, k)` with `1 ≤ k ≤ n` every
chain lies in one row and is finite; for every `n ≥ 1` the pairs `(n, 1), …, (n, n)` are a chain
with `n` elements, and `n - 1` antichains do not even contain all of these pairs; so the claim is
false. There is no longest chain. But if no chain of a partially ordered set has more than `n`
elements, then it is a union of `n` antichains. -/
theorem short_chains :
    (∀ C : Set Pair, IsChain (· ≤ ·) C → (∀ p ∈ C, ∀ q ∈ C, p.n = q.n) ∧ C.Finite) ∧
    (∀ n, IsChain (· ≤ ·) (row n) ∧ (row n).ncard = n) ∧
    (∀ n, 1 ≤ n → ∀ A : Fin (n - 1) → Set Pair, (∀ i, IsAntichain (· ≤ ·) (A i)) →
      ¬ row n ⊆ ⋃ i, A i) ∧
    ¬ Claim ∧
    (¬ ∃ C : Set Pair, IsChain (· ≤ ·) C ∧
      ∀ D : Set Pair, IsChain (· ≤ ·) D → D.ncard ≤ C.ncard) ∧
    (∀ (P : Type*) [PartialOrder P] (n : ℕ),
      (∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ n) →
      ∃ A : Fin n → Set P, (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ ⋃ i, A i = Set.univ) := by
  refine ⟨fun C hC => ⟨fun p hp q hq => (chain_in_row hC hq hp), chain_finite hC⟩,
    fun n => ⟨row_chain n, (row_ncard n).2⟩, fun n hn A hA hcov => ?_, fun claim => ?_, ?_,
    fun P _ n => bounded_chains⟩
  · have := antichains_ge A hA hcov
    omega
  · obtain ⟨m, A, hA, hU⟩ := claim Pair fun _ => chain_finite
    have := antichains_ge (n := m + 1) A hA (hU ▸ Set.subset_univ _)
    omega
  · rintro ⟨C, _, h⟩
    have := h _ (row_chain (C.ncard + 1))
    rw [(row_ncard _).2] at this
    omega

end Arche.Lessons.Next.N8Order.ShortChains
