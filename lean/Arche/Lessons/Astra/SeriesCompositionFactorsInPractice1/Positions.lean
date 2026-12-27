import Mathlib

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Positions

open Finset

abbrev Shuffle (a b : ℕ) := {s : Finset (Fin (a+b)) // s.card = a}

theorem count (a b : ℕ) : Nat.card (Shuffle a b) = (a+b).choose a := by
  rw [Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_fin]

noncomputable def singleLeft (b : ℕ) : Shuffle 0 b ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨∅,rfl⟩
  left_inv s := Subtype.ext (card_eq_zero.mp s.property).symm
  right_inv _ := rfl

noncomputable def singleRight (a : ℕ) : Shuffle a 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨univ,by simp⟩
  left_inv s := Subtype.ext (s.val.eq_univ_of_card (by simp [s.property])).symm
  right_inv _ := rfl

private abbrev Slice (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

variable {n k : ℕ}

def drop (s : Finset (Fin (n+1))) : Finset (Fin n) := univ.filter fun i => i.succ ∈ s

private def shift (s : Finset (Fin n)) := s.map (Fin.succEmb n)

@[simp] private lemma zero_shift (s : Finset (Fin n)) : 0 ∉ shift s := by
  simp [shift,Fin.coe_succEmb]

@[simp] private lemma succ_shift (s : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ shift s ↔ i ∈ s := by simp [shift,Fin.coe_succEmb]

@[simp] private lemma card_shift (s : Finset (Fin n)) : (shift s).card = s.card :=
  card_map _

private lemma restore (s : Finset (Fin (n+1))) (h : 0 ∈ s) :
    insert 0 (shift (drop s)) = s := by
  ext i
  cases i using Fin.cases <;> simp [h,drop]

private lemma restore' (s : Finset (Fin (n+1))) (h : 0 ∉ s) :
    shift (drop s) = s := by
  ext i
  cases i using Fin.cases <;> simp [h,drop]

private def eraseHead (s : Slice (n+1) (k+1)) : Slice n k ⊕ Slice n (k+1) :=
  if h : 0 ∈ s.val then
    .inl ⟨drop s.val,by
      have e := congrArg Finset.card (restore s.val h)
      rw [card_insert_of_notMem (zero_shift _),card_shift,s.property] at e
      exact Nat.succ.inj e⟩
  else
    .inr ⟨drop s.val,by rw [← card_shift,restore' s.val h,s.property]⟩

private def addHead : Slice n k ⊕ Slice n (k+1) → Slice (n+1) (k+1)
  | .inl s => ⟨insert 0 (shift s.val), by simp [s.property]⟩
  | .inr s => ⟨shift s.val, by simp [s.property]⟩

private def peel (n k : ℕ) : Slice (n+1) (k+1) ≃ Slice n k ⊕ Slice n (k+1) where
  toFun := eraseHead
  invFun := addHead
  left_inv s := by
    unfold eraseHead
    split
    · exact Subtype.ext (restore _ ‹_›)
    · exact Subtype.ext (restore' _ ‹_›)
  right_inv := by
    rintro (s|s)
    · unfold eraseHead
      split
      case isFalse h => exact (h (mem_insert_self _ _)).elim
      apply congrArg Sum.inl
      apply Subtype.ext
      change drop (insert 0 (shift s.val)) = _
      ext i
      simp [drop]
    · unfold eraseHead
      split
      case isTrue h => exact (zero_shift s.val h).elim
      apply congrArg Sum.inr
      apply Subtype.ext
      change drop (shift s.val) = _
      ext i
      simp [drop]

private def resize {m n : ℕ} (h : m = n) (k : ℕ) : Slice m k ≃ Slice n k :=
  (finCongr h).finsetCongr.subtypeEquiv (by simp)

/-- A left move selects the initial position. In either case, erase that
position and shift all subsequent indices down by one. -/
noncomputable def split (a b : ℕ) : Shuffle (a+1) (b+1) ≃ Shuffle a (b+1) ⊕ Shuffle (a+1) b :=
  (peel (a+1+b) a).trans (Equiv.sumCongr (resize (by omega) a) (Equiv.refl _))

theorem split_left {a b : ℕ} (s : Shuffle (a+1) (b+1)) :
    (∃ t, split a b s = Sum.inl t) ↔ 0 ∈ s.val := by
  simp only [split,Equiv.trans_apply,peel,Equiv.coe_fn_mk,eraseHead]
  split <;> simp_all

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Positions
