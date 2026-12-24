import Mathlib

namespace Arche.Lessons.Colourings.Rooms

open Finset
variable {I T : Type*} [LinearOrder T] (a b : I → T)

def overlap (i j : I) := ∃ t, t ∈ Set.Icc (a i) (b i) ∧ t ∈ Set.Icc (a j) (b j)

def valid (s : Finset I) (m : ℕ) (f : I → ℕ) :=
  (∀ i ∈ s, f i < m) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → overlap a b i j → f i ≠ f j

/-- x.comb.chromatic.rooms.solution. Peel off a latest start so that
the recursive assignment is made in increasing order of start time. -/
theorem rooms (s : Finset I) (m : ℕ) (hab : ∀ i ∈ s, a i ≤ b i)
    (bound : ∀ t, (s.filter fun i => a i ≤ t ∧ t ≤ b i).card ≤ m) :
    ∃ f, valid a b s m f := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp [valid]⟩
    obtain ⟨i, hi, latest⟩ := exists_max_image s a hs
    obtain ⟨f, low, good⟩ := ih (s.erase i) (erase_ssubset hi)
      (fun j hj => hab j (mem_of_mem_erase hj))
      (fun t => le_trans (card_le_card (filter_subset_filter _ (erase_subset i s))) (bound t))
    let active := s.filter fun j => a j ≤ a i ∧ a i ≤ b j
    have self : i ∈ active := mem_filter.mpr ⟨hi, le_rfl, hab i hi⟩
    have earlier (j : I) (hj : j ∈ s) (ne : j ≠ i) (h : overlap a b i j) :
        j ∈ active.erase i := by
      obtain ⟨t, hit, hjt⟩ := h
      exact mem_erase.mpr ⟨ne, mem_filter.mpr ⟨hj, latest j hj, hit.1.trans hjt.2⟩⟩
    have few : (active.erase i).card < m :=
      lt_of_lt_of_le (card_erase_lt_of_mem self) (bound (a i))
    have less : ((active.erase i).image f).card < (range m).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le few
    obtain ⟨r, hr, free⟩ := exists_mem_notMem_of_card_lt_card less
    have fresh (j : I) (hj : j ∈ s) (ne : j ≠ i) (h : overlap a b i j) : r ≠ f j :=
      fun e => free (mem_image.mpr ⟨j, earlier j hj ne h, e.symm⟩)
    refine ⟨fun j => if j = i then r else f j, ?_, ?_⟩
    · intro j hj
      dsimp
      split
      · exact mem_range.mp hr
      · exact low j (mem_erase.mpr ⟨by assumption, hj⟩)
    · intro j hj k hk ne h
      by_cases ji : j = i
      · subst j
        simpa [Ne.symm ne] using fresh k hk (Ne.symm ne) h
      by_cases ki : k = i
      · subst k
        obtain ⟨t, ht, ht'⟩ := h
        simpa [ji] using (fresh j hj ji ⟨t, ht', ht⟩).symm
      simpa [ji, ki] using good j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne h

end Arche.Lessons.Colourings.Rooms
