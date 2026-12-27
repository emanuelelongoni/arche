import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Profiles

variable {α : Type*} [Fintype α] [DecidableEq α]

def two (p : Finset α × Finset α) := ((p.1 \ p.2).card, (p.1 ∩ p.2).card)
def three (p : Finset α × Finset α) := (two p, (p.2 \ p.1).card)

open Finset

theorem memThree (q : (ℕ × ℕ) × ℕ) :
    q ∈ Set.range (three (α := α)) ↔ q.1.1 + q.1.2 + q.2 ≤ Fintype.card α := by
  rcases q with ⟨⟨x,y⟩,z⟩
  constructor
  · rintro ⟨⟨A,B⟩,e⟩
    simp only [three, two, Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    dsimp
    rw [card_sdiff_add_card_inter, add_comm, card_sdiff_add_card]
    exact card_le_univ _
  intro h
  change x+y+z ≤ Fintype.card α at h
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show x+y ≤ (univ : Finset α).card by rw [card_univ]; omega)
  obtain ⟨C,hc,cy⟩ := exists_subset_card_eq (show y ≤ A.card by omega)
  obtain ⟨D,hd,dz⟩ := exists_subset_card_eq (show z ≤ Aᶜ.card by rw [card_compl]; omega)
  have inside : A ∩ (C ∪ D) = C := by
    ext a
    simp only [mem_inter, mem_union]
    have ca : a ∈ C → a ∈ A := fun h => hc h
    have da : a ∈ D → a ∉ A := fun h => mem_compl.mp (hd h)
    tauto
  have outside : (C ∪ D) \ A = D := by
    ext a
    simp only [mem_sdiff, mem_union]
    have ca : a ∈ C → a ∈ A := fun h => hc h
    have da : a ∈ D → a ∉ A := fun h => mem_compl.mp (hd h)
    tauto
  have total := card_sdiff_add_card_inter A (C ∪ D)
  rw [inside] at total
  refine ⟨(A,C ∪ D),?_⟩
  simp only [three, two, Prod.mk.injEq, inside, outside]
  exact ⟨⟨by omega,cy⟩,dz⟩

theorem memTwo (q : ℕ × ℕ) :
    q ∈ Set.range (two (α := α)) ↔ q.1 + q.2 ≤ Fintype.card α := by
  constructor
  · rintro ⟨⟨A,B⟩,rfl⟩
    simp only [two, card_sdiff_add_card_inter]
    exact card_le_univ _
  intro h
  obtain ⟨p,e⟩ := (memThree (α := α) (q,0)).mpr (by simpa using h)
  exact ⟨p,congrArg Prod.fst e⟩
