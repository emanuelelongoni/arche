import Mathlib
namespace Arche.Lessons.Voting.Median
open Finset
open scoped Classical
variable {N X : Type} [Fintype N] [LinearOrder X] {k : ℕ}

-- The middle order statistic, counting repeated favourites on both sides.
def Middle (k : ℕ) (v : N → X) (m : X) :=
  k < (univ.filter fun i => v i ≤ m).card ∧
  k < (univ.filter fun i => m ≤ v i).card

lemma overlap (n : Fintype.card N = 2*k+1) (p q : N → Prop)
    [DecidablePred p] [DecidablePred q]
    (hp : k < (univ.filter p).card) (hq : k < (univ.filter q).card) :
    ∃ i, p i ∧ q i := by
  let A := univ.filter p
  let B := univ.filter q
  have h := card_union_add_card_inter A B
  have l := card_le_univ (A ∪ B)
  have pos : 0 < (A ∩ B).card := by unfold A B at *; omega
  simpa [A,B,Finset.Nonempty] using card_pos.mp pos

/-- comb.choices.median.proof. Part (b) allows arbitrary fixed reports by the others. -/
theorem median (n : Fintype.card N = 2*k+1) (v : N → X)
    (r : N → X → X → Prop)
    (peak : ∀ i x y, (y < x ∧ x ≤ v i) ∨ (v i ≤ x ∧ x < y) → r i x y)
    (m : X) (hm : Middle k v m) :
    (∀ y, y ≠ m → k < (univ.filter fun i => r i m y).card) ∧
    (∀ (d : N) (w : N → X) (t : X), (∀ i, i ≠ d → w i = v i) →
      Middle k w t → t = m ∨ r d m t) := by
  constructor
  · intro y ne
    rcases lt_or_gt_of_ne ne with h|h
    · apply lt_of_lt_of_le hm.2 (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,peak i m y (.inl ⟨h,(mem_filter.mp hi).2⟩)⟩
    · apply lt_of_lt_of_le hm.1 (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,peak i m y (.inr ⟨(mem_filter.mp hi).2,h⟩)⟩
  · intro d w t fixed ht
    have right (h : v d < m ∨ m ≤ w d) : m ≤ t := by
      obtain ⟨i,hi,wi⟩ := overlap n (fun i => m ≤ v i) (fun i => w i ≤ t) hm.2 ht.1
      by_cases e : i = d
      · subst i; exact (h.resolve_left (not_lt.mpr hi)).trans wi
      rw [fixed i e] at wi
      exact hi.trans wi
    have left (h : m < v d ∨ w d ≤ m) : t ≤ m := by
      obtain ⟨i,hi,wi⟩ := overlap n (fun i => v i ≤ m) (fun i => t ≤ w i) hm.1 ht.2
      by_cases e : i = d
      · subst i; exact wi.trans (h.resolve_left (not_lt.mpr hi))
      rw [fixed i e] at wi
      exact wi.trans hi
    rcases lt_trichotomy (v d) m with h|h|h
    · by_cases hw : w d ≤ m
      · exact .inl (le_antisymm (left (.inr hw)) (right (.inl h)))
      rcases (right (.inl h)).eq_or_lt with e|e
      · exact .inl e.symm
      exact .inr (peak d m t (.inr ⟨h.le,e⟩))
    · rcases lt_trichotomy t m with e|e|e
      · exact .inr (peak d m t (.inl ⟨e,h.ge⟩))
      · exact .inl e
      · exact .inr (peak d m t (.inr ⟨h.le,e⟩))
    · by_cases hw : m ≤ w d
      · exact .inl (le_antisymm (left (.inl h)) (right (.inr hw)))
      rcases (left (.inl h)).eq_or_lt with e|e
      · exact .inl e
      exact .inr (peak d m t (.inl ⟨e,h.le⟩))
end Arche.Lessons.Voting.Median
