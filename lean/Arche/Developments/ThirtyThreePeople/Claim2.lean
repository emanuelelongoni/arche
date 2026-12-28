import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Arche.Developments.ThirtyThreePeople.Claim2

/-!
Certificate for the claim `m2` of `dev.phil.absent.gap.thirty-three-people`: the problem "Answers and
people". An answer is a pair of a person and a sentence.
-/

/-- The answers: each of `33` people judges each of `8` sentences once. -/
abbrev Answer : Type := Fin 33 × Fin 8

/-- The people who gave at least one of the answers in `s`. -/
def people (s : Finset Answer) : Finset (Fin 33) := s.image Prod.fst

/-- Six people give all their answers and a seventh gives two. -/
def bySeven : Finset Answer :=
  Finset.univ.filter fun a => a.1.val < 6 ∨ (a.1.val = 6 ∧ a.2.val < 2)

/-- Everybody gives one answer, and seventeen people give one more. -/
def byAll : Finset Answer :=
  Finset.univ.filter fun a => a.2.val = 0 ∨ (a.2.val = 1 ∧ a.1.val < 17)

/-- However the answers in `s` are chosen, they are at most eight times as many as the people who gave
them. -/
theorem card_le (s : Finset Answer) : s.card ≤ 8 * (people s).card := by
  have h : s ⊆ people s ×ˢ (Finset.univ : Finset (Fin 8)) := fun a ha =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
  have := Finset.card_le_card h
  rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at this

/-- The claim `m2`. There are `264` answers; people who gave the answers in a set `s` gave at most eight
each, so six people gave at most `48`; the smallest possible number of people behind `50` answers is `7`
and the largest is `33`. The examples are those of the text. -/
theorem certificate :
    (Fintype.card Answer = 264 ∧ 33 * 8 = 264) ∧
    (∀ s : Finset Answer, s.card ≤ 8 * (people s).card ∧ ((people s).card ≤ 6 → s.card ≤ 48)) ∧
    (∀ s : Finset Answer, s.card = 50 → 7 ≤ (people s).card ∧ (people s).card ≤ 33) ∧
    (bySeven.card = 50 ∧ (people bySeven).card = 7) ∧
    (byAll.card = 50 ∧ (people byAll).card = 33) ∧
    IsLeast {n | ∃ s : Finset Answer, s.card = 50 ∧ (people s).card = n} 7 ∧
    IsGreatest {n | ∃ s : Finset Answer, s.card = 50 ∧ (people s).card = n} 33 := by
  have h7 : bySeven.card = 50 ∧ (people bySeven).card = 7 := by decide +kernel
  have h33 : byAll.card = 50 ∧ (people byAll).card = 33 := by decide +kernel
  have bounds : ∀ s : Finset Answer, s.card = 50 → 7 ≤ (people s).card ∧ (people s).card ≤ 33 := by
    intro s hs
    have h1 := card_le s
    have h2 := Finset.card_le_univ (people s)
    rw [Fintype.card_fin] at h2
    omega
  refine ⟨⟨by simp, rfl⟩, fun s => ⟨card_le s, fun h => ?_⟩, bounds, h7, h33,
    ⟨⟨_, h7⟩, ?_⟩, ⟨⟨_, h33⟩, ?_⟩⟩
  · have := card_le s
    omega
  · rintro n ⟨s, hs, rfl⟩
    exact (bounds s hs).1
  · rintro n ⟨s, hs, rfl⟩
    exact (bounds s hs).2

end Arche.Developments.ThirtyThreePeople.Claim2
