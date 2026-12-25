import Arche.Lessons.First.W9Counting.Table

set_option autoImplicit false

namespace Arche.Developments.TwoWays.Claim2

open Finset Arche.Lessons.First.W9Counting.Table

/-!
Certificate for the claim `m2` of `dev.comb.tally.double-count.two-ways`, stated in the section "When
one knows only bounds".

A table has a finite set `X` of rows, a finite set `Y` of columns and a set `R ⊆ X × Y` of marks;
`row Y R x` and `col X R y` are the numbers of marks in a row and in a column.
-/

/-- If every row has exactly `a` marks and every column exactly `b`, then the number of marks is `a`
times the number of rows and `b` times the number of columns. -/
theorem exact {α β : Type*} [DecidableEq α] [DecidableEq β] {X : Finset α} {Y : Finset β}
    {R : Finset (α × β)} (hR : R ⊆ X ×ˢ Y) {a b : ℕ} (ha : ∀ x ∈ X, row Y R x = a)
    (hb : ∀ y ∈ Y, col X R y = b) : #R = a * #X ∧ #R = b * #Y := by
  constructor
  · rw [← sum_row hR, sum_congr rfl ha, sum_const, smul_eq_mul, mul_comm]
  · rw [← sum_col hR, sum_congr rfl hb, sum_const, smul_eq_mul, mul_comm]

/-- The teams with a captain: the pairs of a subset of `P` with `k` elements and an element of it. -/
def captains {α : Type*} [DecidableEq α] (P : Finset α) (k : ℕ) : Finset (Finset α × α) :=
  {p ∈ powersetCard k P ×ˢ P | p.2 ∈ p.1}

/-- A team with `k` members has `k` marks in its row. -/
lemma row_captains {α : Type*} [DecidableEq α] (P : Finset α) (k : ℕ) :
    ∀ T ∈ powersetCard k P, row P (captains P k) T = k := by
  intro T hT
  obtain ⟨sub, card⟩ := mem_powersetCard.1 hT
  refine Eq.trans (congrArg Finset.card ?_) card
  ext x
  simp only [captains, mem_filter, mem_product]
  exact ⟨fun h => h.2.2, fun h => ⟨sub h, ⟨hT, sub h⟩, h⟩⟩

/-- The column of a person has a mark for each choice of the other `k - 1` members. -/
lemma col_captains {α : Type*} [DecidableEq α] (P : Finset α) {k : ℕ} (hk : 1 ≤ k) :
    ∀ x ∈ P, col (powersetCard k P) (captains P k) x = (#P - 1).choose (k - 1) := by
  intro x hx
  rw [col, ← card_erase_of_mem hx, ← card_powersetCard]
  refine card_bij' (fun T _ => T.erase x) (fun U _ => insert x U) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [captains, mem_filter, mem_product, mem_powersetCard] at hT ⊢
    exact ⟨erase_subset_erase x hT.1.1, by rw [card_erase_of_mem hT.2.2, hT.1.2]⟩
  · intro U hU
    obtain ⟨sub, card⟩ := mem_powersetCard.1 hU
    have hxU : x ∉ U := fun h => notMem_erase x P (sub h)
    have : insert x U ∈ powersetCard k P := mem_powersetCard.2
      ⟨insert_subset hx (sub.trans (erase_subset x P)), by rw [card_insert_of_notMem hxU]; omega⟩
    simp only [captains, mem_filter, mem_product]
    exact ⟨this, ⟨this, hx⟩, mem_insert_self x U⟩
  · intro T hT
    simp only [captains, mem_filter] at hT
    exact insert_erase hT.2.2
  · intro U hU
    exact erase_insert fun h => notMem_erase x P ((mem_powersetCard.1 hU).1 h)

/-- The teams with a captain, counted by teams and by captains. -/
lemma two {α : Type*} [DecidableEq α] (P : Finset α) (n k : ℕ) (hn : #P = n) (hk : 1 ≤ k)
    (_ : 1 ≤ n) :
    #{p ∈ powersetCard k P ×ˢ P | p.2 ∈ p.1} = k * n.choose k ∧
    #{p ∈ powersetCard k P ×ˢ P | p.2 ∈ p.1} = n * (n - 1).choose (k - 1) := by
  subst hn
  obtain ⟨h1, h2⟩ := exact (R := captains P k) (filter_subset _ _) (row_captains P k)
    (col_captains P hk)
  rw [card_powersetCard] at h1
  exact ⟨h1, by rw [mul_comm]; exact h2⟩

/-- The claim `m2`. -/
theorem certificate :
    -- exactly `a` marks in each row and `b` in each column
    (∀ (α β : Type*) [DecidableEq α] [DecidableEq β] (X : Finset α) (Y : Finset β)
      (R : Finset (α × β)) (a b : ℕ), R ⊆ X ×ˢ Y → (∀ x ∈ X, row Y R x = a) →
      (∀ y ∈ Y, col X R y = b) → a * #X = b * #Y) ∧
    -- teams with a captain from a set `P` of `n` people: counted by teams and by captains
    (∀ (α : Type*) [DecidableEq α] (P : Finset α) (n k : ℕ), #P = n → 1 ≤ k → 1 ≤ n →
      #{p ∈ powersetCard k P ×ˢ P | p.2 ∈ p.1} = k * n.choose k ∧
      #{p ∈ powersetCard k P ×ˢ P | p.2 ∈ p.1} = n * (n - 1).choose (k - 1)) ∧
    -- hence the identity
    (∀ n k : ℕ, 1 ≤ k → 1 ≤ n → k * n.choose k = n * (n - 1).choose (k - 1)) := by
  refine ⟨fun α β _ _ X Y R a b hR ha hb => ?_, fun α _ P n k => two P n k, fun n k hk hn => ?_⟩
  · obtain ⟨h1, h2⟩ := exact hR ha hb
    exact h1.symm.trans h2
  · obtain ⟨h1, h2⟩ := two (range n) n k (card_range n) hk hn
    exact h1.symm.trans h2

end Arche.Developments.TwoWays.Claim2
