import Mathlib
import Arche.Lessons.Designs.Golay
import Arche.Lessons.Designs.Parameters
namespace Arche.Lessons.Designs.GolaySteiner
open Finset Golay Design Parameters
open scoped symmDiff

abbrev Octad := {u : G // (supp u.val).card = 8}
def block (u : Octad) := supp u.val.val

lemma diffCount (s t : Finset I) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have eq : s ∆ t = (s ∪ t) \ (s ∩ t) := by
    ext
    simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  rw [eq,card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
  have := card_union_add_card_inter s t
  have := card_le_card (show s ∩ t ⊆ s ∪ t from inter_subset_left.trans subset_union_left)
  omega

lemma existsBlock (T : Finset I) (ht : T.card = 5) : ∃ u : Octad, T ⊆ block u := by
  obtain ⟨p,hp⟩ := card_pos.mp (show T.card > 0 by omega)
  let w := T.erase p
  have hw : w.card = 4 := by rw [show w = _ from rfl,card_erase_of_mem hp,ht]
  obtain ⟨u,h,_⟩ := perfect p w (notMem_erase _ _)
  let s := supp u.val
  change (s.erase p ∆ w).card ≤ 3 at h
  have ct := diffCount (s.erase p) w
  have := card_le_card (inter_subset_right (s₁ := s.erase p) (s₂ := w))
  have := card_le_card (inter_subset_left (s₁ := s.erase p) (s₂ := w))
  have low : 1 ≤ (s.erase p).card := by omega
  have high : (s.erase p).card ≤ 7 := by omega
  have ne : u ≠ 0 := by
    rintro rfl
    simp [s,supp] at low
  have d := distance u 0 ne
  have zero : supp (0 : G).val = ∅ := by simp [supp]
  rw [zero] at d
  rw [show supp u.val ∆ ∅ = supp u.val by ext; simp [mem_symmDiff]] at d
  change 8 ≤ s.card at d
  have inside : p ∈ s := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at high
    omega
  have := card_erase_of_mem inside
  have sub : w ⊆ s.erase p := by
    have e : s.erase p ∩ w = w :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact e ▸ (show s.erase p ∩ w ⊆ s.erase p from inter_subset_left)
  refine ⟨⟨u,show s.card = 8 by omega⟩,?_⟩
  change T ⊆ s
  intro i hi
  by_cases e : i = p
  · exact e.symm ▸ inside
  exact (mem_erase.mp (sub (mem_erase.mpr ⟨e,hi⟩))).2

noncomputable section
open scoped Classical

/-- comb.designs.golay-steiner.proof, unique octad and count. -/
theorem steiner : (∀ T : Finset I, T.card = 5 → #{u : Octad | T ⊆ block u} = 1) ∧
    Fintype.card Octad = 759 := by
  have cover (T : Finset I) (ht : T.card = 5) : #{u : Octad | T ⊆ block u} = 1 := by
    obtain ⟨u,hu⟩ := existsBlock T ht
    apply card_eq_one.mpr
    use u
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨fun hv => Subtype.ext ?_,by rintro rfl; exact hu⟩
    by_contra ne
    have d := distance v.val u.val ne
    change 8 ≤ (block v ∆ block u).card at d
    have q := diffCount (block v) (block u)
    have := card_le_card (subset_inter hv hu)
    have a : (block v).card = 8 := v.property
    have b : (block u).card = 8 := u.property
    omega
  have sizeI : Fintype.card I = 24 := by simp [I]
  let D : Family I Octad 5 8 1 :=
    ⟨block,by decide,by decide,by omega,by decide,fun u => u.property,cover⟩
  have q := parameters D ∅ (by simp)
  simp only [through,empty_subset,filter_true,card_univ,card_empty,sizeI] at q
  exact ⟨cover,q.trans (by decide)⟩

end
end Arche.Lessons.Designs.GolaySteiner
