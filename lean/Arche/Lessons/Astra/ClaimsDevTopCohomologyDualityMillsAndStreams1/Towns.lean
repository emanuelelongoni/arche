import Mathlib

set_option autoImplicit false
open Finset
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Towns

variable {α : Type*} [DecidableEq α]

/-- Only these incidence properties of a triangulated surface are needed. -/
structure Surface (V : Finset α) (E F : Finset (Finset α)) : Prop where
  edges : E ⊆ powersetCard 2 V
  faces : F ⊆ powersetCard 3 V
  sides : ∀ t ∈ F, powersetCard 2 t ⊆ E
  two : ∀ e ∈ E, (F.filter fun t => e ⊆ t).card = 2

def chi (V : Finset α) (E F : Finset (Finset α)) : ℤ :=
  (V.card : ℤ) - E.card + F.card

variable {V : Finset α} {E F : Finset (Finset α)}

lemma incidences (h : Surface V E F) : E.card * 2 = F.card * 3 := by
  have sides (t : Finset α) (ht : t ∈ F) :
      (E.filter fun e => e ⊆ t) = powersetCard 2 t := by
    ext e
    rw [mem_filter, mem_powersetCard]
    exact ⟨fun he => ⟨he.2, (mem_powersetCard.mp (h.edges he.1)).2⟩,
      fun he => ⟨h.sides t ht (mem_powersetCard.mpr he), he.1⟩⟩
  calc
    E.card * 2 = ∑ _e ∈ E, (2 : ℕ) := by simp
    _ = ∑ e ∈ E, (F.filter fun t => e ⊆ t).card :=
      sum_congr rfl fun e he => (h.two e he).symm
    _ = ∑ t ∈ F, (E.filter fun e => e ⊆ t).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := E) (t := F) (fun e t : Finset α => e ⊆ t)
    _ = ∑ _t ∈ F, (3 : ℕ) := by
      refine sum_congr rfl fun t ht => ?_
      rw [sides t ht, card_powersetCard, (mem_powersetCard.mp (h.faces ht)).2]
      decide
    _ = F.card * 3 := by simp

lemma complete (h : Surface V E F) (hc : E.card = V.card.choose 2) :
    E = powersetCard 2 V ∧ ∀ x ∈ V, ∀ y ∈ V, x ≠ y → {x,y} ∈ E := by
  have eq := eq_of_subset_of_card_le h.edges (by rw [card_powersetCard, hc])
  refine ⟨eq,fun x hx y hy hxy => ?_⟩
  rw [eq,mem_powersetCard]
  exact ⟨insert_subset hx (singleton_subset_iff.mpr hy), by simp [hxy]⟩

theorem certificate (V : Finset α) (E F : Finset (Finset α)) (h : Surface V E F) :
    (E.card : ℤ) = 3 * ((V.card : ℤ) - chi V E F) ∧
    (chi V E F = 0 → 0 < V.card → 7 ≤ V.card) ∧
    (chi V E F = 1 → 1 < V.card → 6 ≤ V.card) ∧
    ((chi V E F = 0 ∧ V.card = 7 ∨ chi V E F = 1 ∧ V.card = 6) →
      E = powersetCard 2 V ∧ ∀ x ∈ V, ∀ y ∈ V, x ≠ y → {x,y} ∈ E) := by
  have count : (E.card : ℤ) = 3 * ((V.card : ℤ) - chi V E F) := by
    have := incidences h
    unfold chi
    omega
  have upper := card_le_card h.edges
  rw [card_powersetCard, Nat.choose_two_right] at upper
  refine ⟨count, ?_, ?_, ?_⟩
  · intro hχ hv
    by_contra! hlt
    have := Nat.mul_le_mul_left V.card (show V.card - 1 ≤ 5 by omega)
    omega
  · intro hχ hv
    by_contra! hlt
    have := Nat.mul_le_mul_right (V.card - 1) (show V.card ≤ 5 by omega)
    omega
  · intro he
    apply complete h
    rcases he with ⟨hχ,hv⟩ | ⟨hχ,hv⟩
    · rw [hv, show Nat.choose 7 2 = 21 by decide]
      omega
    · rw [hv, show Nat.choose 6 2 = 15 by decide]
      omega

end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Towns
