import Mathlib

namespace Arche.Lessons.Astra.ClaimsShareSecret1.Locks
open Finset

abbrev Person := Fin 11
abbrev Group := Finset Person

/-- Each lock is labelled by the people who lack its key. -/
def opens {L : Type} (locks : Finset L) (lack : L → Group) (G : Group) :=
  ∀ l ∈ locks, ∃ i ∈ G, i ∉ lack l

def valid {L : Type} (locks : Finset L) (lack : L → Group) :=
  (∀ G : Group, G.card = 6 → opens locks lack G) ∧
  (∀ G : Group, G.card = 5 → ¬ opens locks lack G)

def keys {L : Type} (locks : Finset L) (lack : L → Group) (i : Person) :=
  locks.filter fun l => i ∉ lack l

def groups := powersetCard 5 (univ : Group)

lemma size : groups.card = 462 := by
  rw [groups, card_powersetCard, card_univ, Fintype.card_fin]
  decide

lemma per_person (i : Person) : (keys groups id i).card = 252 := by
  have e : keys groups id i = powersetCard 5 (univ.erase i) := by
    ext G
    simp [keys, groups, mem_powersetCard, subset_erase, and_comm]
  rw [e, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  decide

lemma construction : valid groups id := by
  constructor
  · intro G hG l hl
    by_contra! h
    have sub : G ⊆ l := fun i hi => h i hi
    have := card_le_card sub
    have := (mem_powersetCard.mp hl).2
    omega
  intro G hG ho
  obtain ⟨i,hi,n⟩ := ho G (mem_powersetCard.mpr ⟨subset_univ _,hG⟩)
  exact n hi

lemma necessary {L : Type} {locks : Finset L} {lack : L → Group} (v : valid locks lack) :
    groups ⊆ locks.image lack := by
  intro G hG
  have five := (mem_powersetCard.mp hG).2
  have fail := v.2 G five
  unfold opens at fail
  push Not at fail
  obtain ⟨l,hl,n⟩ := fail
  refine mem_image.mpr ⟨l,hl,Subset.antisymm ?_ (fun i hi => n i hi)⟩
  intro i hi
  by_contra ne
  obtain ⟨j,hj,hj'⟩ := v.1 (insert i G) (by rw [card_insert_of_notMem ne,five]) l hl
  rcases mem_insert.mp hj with rfl | m
  · exact hj' hi
  exact hj' (n _ m)

theorem locks :
    (∀ {L : Type} (T : Finset L) (lack : L → Group), valid T lack →
      462 ≤ T.card ∧ ∀ i, 252 ≤ (keys T lack i).card) ∧
    (∃ (T : Finset Group) (lack : Group → Group), valid T lack ∧ T.card = 462 ∧
      ∀ i, (keys T lack i).card = 252) := by
  refine ⟨?_, groups, id, construction, size, per_person⟩
  intro L T lack v
  have sub := necessary v
  constructor
  · rw [← size]
    exact (card_le_card sub).trans card_image_le
  intro i
  have s : keys groups id i ⊆ (keys T lack i).image lack := by
    intro G hG
    obtain ⟨m,n⟩ := mem_filter.mp hG
    obtain ⟨l,hl,rfl⟩ := mem_image.mp (sub m)
    exact mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,n⟩,rfl⟩
  rw [← per_person i]
  exact (card_le_card s).trans card_image_le

end Arche.Lessons.Astra.ClaimsShareSecret1.Locks
